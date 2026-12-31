"""Verify current theorem reports (not a replacement for Lean)."""
import re, sys
from pathlib import Path
from verify import ROOT

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check(log):
    names = re.findall(r"^#print axioms (\S+)", (ROOT/"checks/Seed.lean").read_text(encoding="utf8"), re.M)
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicated theorem list.")
    for marker in ("Build completed successfully", "checks/Target.lean", "checks/Seed.lean", "checks/Final.lean"):
        if marker not in log:
            raise SystemExit("Missing "+marker)
    if re.search(r"\berror:|\bsorryAx\b|declaration uses .sorry.", log):
        raise SystemExit("Errors or proof placeholders in log.")
    body = log.split("checks/Seed.lean",1)[1].split("checks/Final.lean",1)[0]
    entries = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", body, re.M)
    if [n for n,_ in entries] != names:
        raise SystemExit("Seed.lean and printed axiom reports differ.")
    deps = {x.strip() for _,a in entries for x in a.split(",") if x.strip()}
    if deps - ALLOWED:
        raise SystemExit(f"Unapproved axioms: {sorted(deps-ALLOWED)}")
    print(f"Checked {len(entries)} theorem reports. Axiom union: {', '.join(sorted(deps))}.")
    final = log.split("checks/Final.lean",1)[1]
    final_entries = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", final, re.M)
    if "solution" not in names or len(final_entries) != 1 or final_entries[0][0] != "solution":
        raise SystemExit("Missing final solution axiom report.")
    final_deps = {x.strip() for x in final_entries[0][1].split(",") if x.strip()}
    seed_deps = {x.strip() for x in dict(entries)["solution"].split(",") if x.strip()}
    if final_deps != seed_deps or final_deps - ALLOWED:
        raise SystemExit("Inconsistent or unapproved final axioms.")
    print(f"Final solution: {', '.join(sorted(final_deps)) or 'no axioms'}.")
    print("Verified: solution : ¬ AtlasA.TCS6555.")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 tools/audit.py checks/round02.txt")
    check(Path(sys.argv[1]).read_text(encoding="utf8"))
