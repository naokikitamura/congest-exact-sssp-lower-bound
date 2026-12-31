#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")/.." && pwd); cd "$p"
if test -x "$p/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then export PATH="$p/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"; fi
mkdir -- "$1"; out=$(realpath "$1")
src=submissions/prove2me/solution.lean
python3 - <<'PY'
import json,hashlib
from pathlib import Path as P
p=P("submissions/prove2me")
assert hashlib.sha256((p/"solution.lean").read_bytes()).hexdigest()==json.loads((p/"solution.manifest.json").read_text())["solution_sha256"]
PY
lake build +Definitions.Def_TCS500_A_Network
cp "$src" "$out/Direct250.lean"
printf '\nexample : ¬ AtlasA.TCS6555 := solution\n#print axioms solution\n' >> "$out/Direct250.lean"
cmp -n "$(stat -c %s "$src")" "$src" "$out/Direct250.lean"
lake env lean -DautoImplicit=false --root="$out" -o "$out/Direct250.olean" "$out/Direct250.lean" > "$out/lean.log" 2>&1
grep -Fx "'solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/lean.log"
(cd "$out"; sha256sum Direct250.lean Direct250.olean lean.log > compiled.sha256)
