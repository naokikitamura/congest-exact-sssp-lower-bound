#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")/.." && pwd); cd "$p"
if test -x "$p/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then export PATH="$p/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"; fi
d=$(realpath -e "$1"); mkdir -- "$2"; o=$(realpath "$2")
(cd "$d"; sha256sum -c compiled.sha256)
cmp -n "$(stat -c %s submissions/prove2me/solution.lean)" submissions/prove2me/solution.lean "$d/Direct250.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; "$2" Direct250 -- solution' _ "$d" "${LEAN4EXPORT:?}" > "$o/solution.ndjson" 2> "$o/export.stderr"
cd "$o"; sha256sum solution.ndjson > solution.sha256
python3 "$p/verification/inspect_export.py" solution.ndjson | tee export-summary.json
cat > nanoda.json <<'JSON'
{"export_file_path":"solution.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"unsafe_permit_all_axioms":false,"nat_extension":true,"string_extension":true,"num_threads":2,"stack_size_bytes":67108864,"print_axioms":true,"pp_to_stdout":true,"pp_declars":["solution"],"print_success_message":true}
JSON
"${NANODA:?}" nanoda.json 2>&1 | tee nanoda.log
python3 - <<'PY'
import json,pathlib
n=json.load(open("export-summary.json"))["declarations"]
assert f"Checked {n} declarations with no errors" in pathlib.Path("nanoda.log").read_text().splitlines()
PY
