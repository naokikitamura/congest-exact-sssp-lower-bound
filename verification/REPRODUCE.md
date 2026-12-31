# Reproduce TCS-6555
The commands are local, not submissions. Install Git, Python, Lean 4.33.1 via elan, native compiler, zstd and Rust/Cargo on Linux x86_64 (WSL is an option); allow several GiB for dependencies. From repository root:
```sh
set -euo pipefail
P="$PWD"; W=$(mktemp -d)
python3 tools/verify.py
sha256sum -c checks/source_snapshot.sha256
python3 verification/scan_sources.py
python3 verification/fetch_official.py
python3 tools/prepare.py > "$W/modular.log" 2>&1
python3 tools/audit.py "$W/modular.log"
lake env lean -DautoImplicit=false checks/ExactTarget.lean
bash verification/build_tools.sh "$W/tools"
export LEAN4EXPORT="$W/tools/lean4export/.lake/build/bin/lean4export"
export NANODA="$W/tools/nanoda_lib/target/release/nanoda_bin"
bash verification/build_conron.sh "$W/con-ron"
export CONRON="$W/con-ron/target/release/con-ron"
bash verification/controls.sh "$W/controls"
bash verification/compile_direct.sh "$W/direct"
bash verification/run_export.sh "$W/direct" "$W/export"
bash verification/run_conron.sh "$W/export" "$W/con-ron-result"
```
For each run require an actual successful exit and, for Nanoda, the explicit no-errors declaration count. The export script checks the exact target and permitted axiom inventory; con-ron independently checks the export in verified mode. Do not treat the exporter itself as an independent checker. Reusing pinned Mathlib caches is distinct from reusing a compiled project proof. The upstream definition retrieval only downloads public data.

To check the expanded official type against the direct submission, after compile_direct.sh:
```sh
cp verification/ExactDirect.lean "$W/direct/ExactDirect.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DautoImplicit=false --root="$1" "$1/ExactDirect.lean"' _ "$W/direct"
```
