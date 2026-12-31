# Verification report — TCS-6555
Prepared 2026-12-31 JST, from checkpoint TCS250_v7_Lean_02(1).zip (SHA-256 f78ff11cccc86ba65790c29db2101b6d29fbf5c5aa2bd373704f07c6417e9d8a).
The frozen original checkpoint records a successful 2,144-job integrated build and 1,211 axiom reports. A fresh modular rebuild with pinned dependency caches was stopped before completion (see partial log); the archived checkpoint build succeeded. The separately compiled immutable direct payload passed Lean type and axiom checking. Nanoda (0.4.33) accepted 22,380 exported declarations with no errors. con-ron independently accepted the same export in verified mode (exit 0; 21023 declarations). No remote Prove2Me acceptance, TCS500 recognition, comprehensive novelty review or completed human mathematical scrutiny is claimed.

| Check | Result |
|---|---|
| Archived reference and 101 ported module hashes | PASS |
| Current upstream pinned three definitions and positive theorem stub | PASS |
| 135 frozen source/config paths, byte-identical to checkpoint | PASS |
| Source scan (comments/strings excluded, 132 files) | PASS |
| Synthetic Nanoda allowed/forbidden/ill-typed controls | PASS |
| Fresh modular build + axiom report audit | incomplete (stopped) |
| Expanded exact target | PASS |
| Direct payload Lean and final axioms | PASS |
| Export target and axiom inventory; Nanoda replay | PASS, 22380 declarations |
| con-ron verified-mode replay | PASS (exit 0) |

The direct payload was regenerated from 125 modules and matched the archived candidate byte for byte. Its SHA-256 is d80bf644ae854f58e577fce02f986998cbfee1ee4e5672c5fc2c37fcd9dc903a. Its original candidate header refers to the prevalidation status, retained to preserve exact bytes; this report records subsequent checks. The exact theorem is `solution : ¬ AtlasA.TCS6555`. The positive official benchmark stub was fetched only for comparison, never imported as proof. The shared modules are derived from the published #285 companion: 93 unchanged and 8 adapted or extracted, with all 101 original-source hashes matching companion files. The #285 final streaming theorem itself is not used.

The toolchain and pinned Mathlib dependency caches, exporter and checker binaries were reused from the #285 validation environment. No previously compiled #250 project-specific modules were reused in the new builds. Checker revisions and binary hashes appear in verification/logs/tool-versions.txt; the exporter has only its Lean toolchain file adjusted to 4.33.1. The same term export is checked by both independent implementations. An exact target type and axiom inventory are checked in the export (when available). This does not establish exhaustive novelty, human proof understanding, comparison with every informal model, or scholarly validation.
