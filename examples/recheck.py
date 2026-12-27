"""Replay the four definition checks and the CLI. Uses only the standard library."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(module, *options, data=b''):
    result = subprocess.run([sys.executable,'-IB',module+'.py',*options],
        cwd=HERE, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env=dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
                 MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1'))
    require(not result.returncode and not result.stderr, (module, result.returncode, result.stderr[:500]))
    return result.stdout


def main():
    reference=(HERE/'controls.json').read_bytes()
    require(run('verify_controls')==reference, 'definition checks or certificate file changed')
    tests=json.loads(reference)
    require(list(tests)==['leaf','bare','C4','K4'], 'unexpected test set')
    totals=[0]*4
    for name,check in tests.items():
        graph=(HERE/'inputs'/(name+'.json')).read_bytes()
        answer=check['result']
        require(json.loads(run('criterion','--certificates',data=graph))==answer, name+' proofs')
        plain={k:v for k,v in answer.items() if k!='recovered'}
        require(json.loads(run('criterion',data=graph))==plain,name+' decision')
        counts=[check['orders'],check['identities_checked'],len(check['witnesses']),check['altered_rejected']]
        totals=[x+y for x,y in zip(totals,counts)]
        print(name, 'values',answer['number'],'N',check['N'],'dimensions',answer['dimensions'],
              'recovered',len(answer['recovered']),'of',answer['pair_count'],'witnesses',counts[2])
    require(totals==[5808,31872,25,4],totals)
    print('PASS: original orders %d, identity evaluations %d, missing-product witnesses %d, corrupt identities rejected %d'%tuple(totals))
    print('PASS: 8 CLI results (four cases, with and without identities)')


if __name__=='__main__':
    main()
