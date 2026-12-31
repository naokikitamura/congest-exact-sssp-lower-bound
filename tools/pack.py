"""Write a new private checkpoint next to the project. No downloads or upload."""
from pathlib import Path
import sys, zipfile
from verify import ROOT, verify

def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python tools/pack.py ../TCS250_v7_Lean_02.zip")
    dest = Path(sys.argv[1]).resolve()
    if ROOT in dest.parents or dest.suffix.lower() != ".zip":
        raise SystemExit("Choose a .zip file outside the project directory.")
    verify()
    keep = [ROOT / f for f in ("README_ja.md", "PROMPT_ja.md", "STATUS.md", "lean-toolchain",
            "lakefile.lean", "lake-manifest.json", ".gitignore", ".gitattributes", "Reach250.lean", "Reach285.lean")]
    for folder in ["Definitions", "Reach250", "Reach285", "reference", "drafts", "paper", "reduction", "tools", "docs", "checks"]:
        for p in sorted((ROOT / folder).rglob("*")):
            if p.is_symlink():
                raise SystemExit(f"Symlink not supported: {p}")
            if p.is_file() and p.suffix in (".lean", ".in", ".tex", ".sh", ".md", ".txt",
                    ".py", ".pdf", ".json", ".sha256") and not p.name.startswith("."):
                keep.append(p)
    if any(p.is_symlink() or not p.is_file() for p in keep):
        raise SystemExit("Missing file or unexpected symlink.")
    # Use an explicit folder name even if the private workspace renames the extracted folder.
    with zipfile.ZipFile(dest, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in keep:
            z.write(p, "TCS250_v7/" + p.relative_to(ROOT).as_posix())
    with zipfile.ZipFile(dest) as z:
        bad = z.testzip()
        if bad is not None:
            raise SystemExit(f"CRC failed: {bad}")
        print(f"{len(z.namelist())} files written to {dest}")

if __name__ == "__main__":
    main()
