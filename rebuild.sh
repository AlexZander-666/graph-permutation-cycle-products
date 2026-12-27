#!/bin/bash
set -eu
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")/P18-Lean"
pkgs="$(realpath "${P18_PACKAGES:?set P18_PACKAGES to the dependency directory}")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
python3 -IBu verify.py --packages "$pkgs" --fresh
export LEAN_PATH="$PWD/verified/compiled"
for dep in $(python3 -IB -c 'import json;print(*(p["name"] for p in json.load(open("lake-manifest.json"))["packages"]))'); do
  export LEAN_PATH="$LEAN_PATH:$pkgs/$dep/.lake/build/lib/lean"
done
for mod in Audit Contract; do
  lean -j1 -DwarningAsError=true -o "verified/compiled/$mod.olean" "$mod.lean" >"verified/$mod.check"
  leanchecker -v "$mod" >"verified/$mod.kernel"
  grep -Fx "replaying $mod" "verified/$mod.kernel"
done
cmp verified/Audit.check verified/audit.stdout
echo "Canonical statements and audit replayed"
