# Optimal exact SSSP in CONGEST — TCS500 #250 (TCS-6555)
**AI-led formal disproof candidate.** Human contributor/contact: Naoki Kitamura; GPT-6.3 Astra reported. Human detailed mathematical scrutiny remains incomplete.

Official target: https://vaclavrozhon.github.io/TCS500/#TCS-6555 • https://prove2.me/theorems/4b267f4b-b28b-5d8a-8ffd-98df2d0236d4
```lean
theorem solution : ¬ AtlasA.TCS6555 :=
  Reach250.sufficient_b_one Reach250.Root.no_linear_weights
```

The candidate rules out the uniform randomized algorithm with a fixed polylogarithmic overhead over sqrt(n)+D in the pinned model already for weight exponent b=1. A fixed-topology weighted undirected graph converts directed reachability into exact shortest-path distance equality. The blocked CONGEST simulation uses the shared finite communication hardness theorem, **not** the #285 streaming theorem. The companion is https://github.com/naokikitamura/directed-reachability-streaming-lower-bound/releases/tag/v1.0.0. The usual tilde-Omega(sqrt(n)+D) bound alone does not exclude the stated algorithm; no quantitative exponent for all n,D or approximate-SSSP lower bound is claimed. See paper/main.pdf and the formal sources.

## Verification
The frozen original checkpoint records a successful 2,144-job integrated build and 1,211 axiom reports. A fresh modular rebuild with pinned dependency caches was stopped before completion (see partial log); the archived checkpoint build succeeded. The separately compiled immutable direct payload passed Lean type and axiom checking. Nanoda (0.4.33) accepted 22,380 exported declarations with no errors. con-ron independently accepted the same export in verified mode (exit 0; 21023 declarations). No remote Prove2Me acceptance, TCS500 recognition, comprehensive novelty review or completed human mathematical scrutiny is claimed.
The separately compiled direct submission was verified by Lean and both independent term checkers.
See docs/INDEPENDENT_VERIFICATION.md and verification/logs/. The standard final axioms are propext, Classical.choice, Quot.sound (no additional axioms reported).
Run verification/REPRODUCE.md and checks/source_snapshot.sha256. No proof-specific compiled modules are distributed. See docs/AI_AND_REVIEW.md and LICENSE-NOTE.md for attribution and scope.

## Contents
- Definitions/: unchanged pinned official model.
- Reach285/: 101 shared modules, 93 unchanged, 8 ported.
- Reach250/: 26 problem-specific proof modules.
- checks/: archived and new evidence.
- paper/: original manuscript and pdfLaTeX source.
- submissions/: prepared forms and local submission helper.
- verification/: independent checking scripts and logs.
