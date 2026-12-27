"""Offline, one-module-at-a-time verification. All output remains under this package."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
SOURCE = re.compile(r'^(?:@\[[^]]+\]\s+)?(lemma|theorem|def|abbrev|inductive)\s+(\w+)')
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", re.M)


def require(test, msg):
    if not test:
        raise ValueError(msg)


def hashes(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def audit(data, targets):
    result = REPORT.findall(data)
    require([name for name, _ in result] == targets, 'audit missing, repeated, truncated or reordered')
    require(len(targets) == len(set(targets)) > 0, 'invalid declaration list')
    for name, raw in result:
        deps = {a.strip() for a in raw.split(',') if a.strip()}
        require(deps <= ALLOW, name + ' unexpected axioms ' + str(deps - ALLOW))
    require('sorryAx' not in data and 'error:' not in data and 'warning:' not in data, 'bad diagnostic')
    return result


def negative_controls():
    line = "'P18.a' depends on axioms:\n[propext,\n Classical.choice, Quot.sound]\n"
    extra = "'P18.b' does not depend on any axioms\n"
    names = ['P18.a', 'P18.b']
    audit(line + extra, names)
    for bad in [line.replace('Quot.sound', 'sorryAx') + extra, line + line + extra,
                line.replace(']', '') + extra, line, extra + line]:
        try:
            audit(bad, names)
        except ValueError:
            continue
        raise ValueError("failed to reject altered audit output")
    print('parser controls: multiline normal accepted, 5/5 corrupt outputs rejected', flush=True)


def local_closure():
    pending = set()
    order = []
    def visit(mod):
        if mod in order:
            return
        require(mod not in pending, "dependency cycle: " + mod)
        pending.add(mod)
        path = ROOT / (mod.replace('.', '/') + '.lean')
        require(path.is_file() and not path.is_symlink(), "missing source " + mod)
        content = path.read_text()
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|run_tac|set_option)\b|#eval', content), 'unchecked construct ' + mod)
        for dep in re.findall(r'^import (\S+)\s*$', content, re.M):
            if not dep.startswith('Mathlib.'):
                visit(dep)
        order.append(mod)
        pending.remove(mod)
    visit('Question84')
    all_modules = {'P18.' + x.stem for x in (ROOT / 'P18').glob('*.lean')} | {'Question84'}
    require(set(order) == all_modules, 'unreachable or missing modules')
    index = []
    for m in ['Question84', *sorted(all_modules - {'Question84'})]:
        rel = m.replace('.', '/') + '.lean'
        for i, line in enumerate((ROOT / rel).read_text().splitlines(), 1):
            decl = SOURCE.match(line)
            if decl:
                index.append(('P18.' + decl[2], rel, str(i), decl[1]))
    expect = ''.join('\t'.join(t) + '\n' for t in index)
    require((ROOT / 'names.tsv').read_text() == expect, 'source/declaration index difference')
    targets = [x[0] for x in index]
    src = (ROOT / 'Audit.lean').read_text()
    require(src.startswith('import Question84\n'), 'unexpected public entry')
    for cmd in ('#check ', '#print axioms '):
        require([s[len(cmd):] for s in src.splitlines() if s.startswith(cmd)] == targets, cmd + 'name difference')
    return order, targets


def check_sources():
    lines = (ROOT / 'sources.sha256').read_text().splitlines()
    names = []
    for line in lines:
        digest, rel = line.split('  ', 1)
        p = ROOT / rel
        require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(ROOT), 'bad path ' + rel)
        require(hashes(p) == digest, 'changed file ' + rel)
        names.append(rel)
    required = {'Question84.lean', 'Audit.lean', 'verify.py', 'names.tsv', 'lakefile.toml',
                'lean-toolchain', 'lake-manifest.json'} | {'P18/' + p.name for p in (ROOT / 'P18').glob('*.lean')}
    require(len(set(names)) == len(names) and set(names) == required, 'source manifest difference')
    print(f'sources verified: {len(names)}, manifest sha256 {hashes(ROOT/"sources.sha256")}', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--packages', type=Path, default=os.environ.get('P18_PACKAGES', str(ROOT / '.lake/packages')))
    parser.add_argument('--toolchain', type=Path, default=os.environ.get('P18_TOOLCHAIN', str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1')))
    parser.add_argument('--out', default='verified')
    parser.add_argument('--fresh', action='store_true', help='also replay the entire import environment from empty')
    args = parser.parse_args()
    require(re.fullmatch(r'[a-zA-Z0-9_-]+', args.out), 'use a simple unused output directory name')
    out = ROOT / args.out
    out.mkdir(mode=0o700)
    (out/'tmp').mkdir()
    objects = out/'compiled'
    (objects/'P18').mkdir(parents=True)
    os.chdir(ROOT)
    start = time.monotonic()
    print(utc(), platform.system(), platform.machine(), 'Python', sys.version.split()[0], flush=True)
    negative_controls()
    check_sources()
    order, targets = local_closure()
    pkgs = args.packages.resolve(strict=True)
    bindir = args.toolchain.resolve(strict=True) / 'bin'
    env = dict(os.environ, OMP_NUM_THREADS='1', LEAN_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
               MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', GIT_OPTIONAL_LOCKS='0',
               TMPDIR=str(out/'tmp'), PATH=str(bindir) + os.pathsep + os.environ['PATH'])
    for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'):
        env.pop(key, None)
    def read(*cmd):
        return subprocess.check_output(cmd, env=env, text=True, stderr=subprocess.STDOUT).strip()
    locked = json.loads((ROOT / 'lake-manifest.json').read_text())['packages']
    deps = []
    for pkg in locked:
        p = pkgs/pkg['name']
        rev = read('git', '-C', p, 'rev-parse', 'HEAD')
        require(pkg['type'] == 'git' and rev == pkg['rev'], 'dependency mismatch ' + pkg['name'])
        require(not read('git', '-C', p, 'status', '--porcelain','--untracked-files=no'), 'modified dependency ' + pkg['name'])
        print('locked', pkg['name'], rev, flush=True)
        if (p/'.lake/build/lib/lean').is_dir():
            deps.append(str(p/'.lake/build/lib/lean'))
    env['LEAN_PATH'] = os.pathsep.join([str(objects)] + deps)
    version = read(bindir/'lean','--version')
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version, 'Lean version difference')
    require((ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1', 'toolchain mismatch')
    print(version, read(bindir/'lake','--version'), 'jobs=1', flush=True)
    print('build',len(order),'modules, audit',len(targets),'named declarations',flush=True)
    def run(tag, *cmd):
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        t = time.monotonic()
        result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        record = dict(tag=tag, utc=utc(), wall=round(time.monotonic()-t,4), user=round(after.ru_utime-before.ru_utime,4),
                      system=round(after.ru_stime-before.ru_stime,4), maxrss_cumulative=after.ru_maxrss,
                      code=result.returncode, cmd=[str(c) for c in cmd])
        with (out/'run.jsonl').open('a') as f:
            f.write(json.dumps(record)+'\n')
        (out/(tag+'.stdout')).write_bytes(result.stdout)
        (out/(tag+'.stderr')).write_bytes(result.stderr)
        print(record['utc'], tag, 'wall',record['wall'], 'status',result.returncode, flush=True)
        if result.returncode:
            print((result.stdout + result.stderr).decode(errors='replace')[:3500],flush=True)
        result.check_returncode()
        return result.stdout.decode()
    for mod in order:
        path = mod.replace('.', '/')
        run('build-'+mod,'lean','-j1','-DwarningAsError=true','-o',objects/(path+'.olean'),path+'.lean')
    log = run('audit','lean','-j1','-DwarningAsError=true','Audit.lean')
    reports = audit(log, targets)
    for name in targets:
        require(re.search(r'^'+re.escape(name)+r'(?:\.\{|[ :])',log,re.M) is not None, 'type absent: '+name)
    (out/'axioms.json').write_text(json.dumps({name:[s.strip() for s in a.split(',') if s.strip()]
        for name,a in reports},indent=2)+'\n')
    print('audit complete',len(reports),'approved axiom set',sorted(ALLOW), flush=True)
    for mod in order:
        output = run('replay-'+mod,'leanchecker','-v',mod)
        require(output.strip() == 'replaying '+mod, 'wrong replay target: '+output)
    if args.fresh:
        log = run('fresh-Question84','leanchecker','-v','--fresh','Question84')
        require('replaying Question84 with --fresh' in log, 'fresh replay target missing')
    check_sources()
    rows = [json.loads(s) for s in (out/'run.jsonl').read_text().splitlines()]
    metrics = dict(utc=utc(), modules=len(order), audits=len(reports), fresh=args.fresh,
        wall=round(time.monotonic()-start,3),user=round(sum(r['user'] for r in rows),3),
        system=round(sum(r['system'] for r in rows),3),peak_child_rss_KiB=max(r['maxrss_cumulative'] for r in rows))
    (out/'summary.json').write_text(json.dumps(metrics,indent=2)+'\n')
    print('PASS',metrics,flush=True)


if __name__ == '__main__':
    main()
