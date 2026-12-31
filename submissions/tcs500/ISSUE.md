Title: [TCS-6555 / #250] AI-led Lean formal disproof candidate for optimal exact SSSP in CONGEST

Dear TCS500 maintainers,

I would like to report a candidate for the negative answer to TCS-6555 (#250). The pinned official statement is unchanged:
```lean
theorem solution : ¬ AtlasA.TCS6555 :=
  Reach250.sufficient_b_one Reach250.Root.no_linear_weights
```
The candidate excludes a uniform randomized exact SSSP algorithm with a fixed polylogarithmic overhead over sqrt(n)+D on all eligible undirected weighted CONGEST networks already for weights bounded by n. It uses the same finite communication hardness construction as my TCS-6556 (#285) artifact, not the streaming theorem itself. A public-topology weighted gadget realizes a directed reachability test as exact distance equality; blocked simulation and a finite coins table contradict the root communication bound.
The frozen original checkpoint records a successful 2,144-job integrated build and 1,211 axiom reports. A fresh modular rebuild with pinned dependency caches was stopped before completion (see partial log); the archived checkpoint build succeeded. The separately compiled immutable direct payload passed Lean type and axiom checking. Nanoda (0.4.33) accepted 22,380 exported declarations with no errors. con-ron independently accepted the same export in verified mode (exit 0; 21023 declarations). No remote Prove2Me acceptance, TCS500 recognition, comprehensive novelty review or completed human mathematical scrutiny is claimed.

- Release: https://github.com/naokikitamura/congest-exact-sssp-lower-bound/releases/tag/v1.0.0 (verify before reporting)
- Hexagon: [insert actual public URL or explicitly note pending]
- Prove2Me: https://prove2.me/theorems/4b267f4b-b28b-5d8a-8ffd-98df2d0236d4
- Prove2Me submission and verdict: [insert actual ID and status]
- Companion: https://github.com/naokikitamura/directed-reachability-streaming-lower-bound/releases/tag/v1.0.0

The research was AI-led (GPT-6.3 Astra reported), under my direction. My detailed human understanding and scrutiny are incomplete. I request independent verification, especially of model correspondence, the shared communication hardness theorem and the CONGEST-specific graph gadget and simulation, and assessment of existing research. Please treat this as a solution candidate until assessed and recognized.

Thank you,
Naoki Kitamura
