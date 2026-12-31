# Hexagon 記入用（#250）
Title: An AI-led Lean formal disproof candidate for optimal exact single-source shortest paths in CONGEST

Abstract:
We describe an AI-led Lean proof candidate for TCS500 problem 250 (TCS-6555), the existence of a uniform randomized exact single-source shortest paths algorithm in CONGEST running in O((sqrt(n)+D) polylog n) rounds on every eligible graph. The recorded formal proof negates the pinned official proposition already for linear integer weights. It uses the finite communication hardness construction shared with the companion directed reachability proof, but not the streaming theorem itself. A weighted graph with public topology, a potential-based exact distance test and a blocked communication simulation give the contradiction. The direct proof was freshly checked by Lean, and the exported terms were accepted by Nanoda and con-ron. Formal verification does not establish novelty or equivalence to every informal algorithmic model; external assessment is pending. The human contributor has not completed detailed understanding or scrutiny of the proof.

Primary subject: cs.DC — Distributed, Parallel, and Cluster Computing
Cross-list: cs.DS — Data Structures and Algorithms; cs.CC — Computational Complexity; cs.LO — Logic in Computer Science (if supported)
Tags: CONGEST, exact single-source shortest paths, communication complexity, lower bounds, Lean 4
MSC (each separate): 68Q11, 68Q17, 68R10, 03B35
Contributor: Naoki Kitamura (ORCID from account)
Text origin: Primarily AI-generated text
Human understanding: no parts, ONLY if true; change if understanding differs.
AI: OpenAI ChatGPT / GPT-6.3 Astra (reported by contributor)
License: CC BY 4.0 for original paper alone, with contributor's rights.
Author comments: The frozen original checkpoint records a successful 2,144-job integrated build and 1,211 axiom reports. A fresh modular rebuild with pinned dependency caches was stopped before completion (see partial log); the archived checkpoint build succeeded. The separately compiled immutable direct payload passed Lean type and axiom checking. Nanoda (0.4.33) accepted 22,380 exported declarations with no errors. con-ron independently accepted the same export in verified mode (exit 0; 21023 declarations). No remote Prove2Me acceptance, TCS500 recognition, comprehensive novelty review or completed human mathematical scrutiny is claimed.
Artifact: https://github.com/naokikitamura/congest-exact-sssp-lower-bound/releases/tag/v1.0.0 (planned; confirm availability before submission)
Companion: https://github.com/naokikitamura/directed-reachability-streaming-lower-bound/releases/tag/v1.0.0
Do not upload proof sources with the paper under the uniform license. Use only the paper-only TeX ZIP after checking public URL. No formalization provider ID until actual acceptance.
