# AGENTS.md — erdos-142-iter136-audited-lean4

This repository is the audited, compiler-verified zero-Mathlib Lean 4.36.0 reconstruction and forensic audit of the 131-module Erdős Problem #142 research corpus (Iterations 1–136).

## Hard Rules (Build Standard v1.2.0)

1. **Erdős #142 remains OPEN worldwide.** Never claim an asymptotic formula for $r_k(N)$, never claim the external leaderboard was cleared, and never treat conditional implications or finite checks as solutions of the open problem.
2. **Preserve the raw-vs-audited distinction.** The original unedited browser-session extracts compiled at **3/131** under Lean 4.36.0 because the original web sandbox checked strings with Python rather than invoking `lean`. Every module in `Iter136Audited/` explicitly documents its provenance, audit status, epistemic class, and any mathematical defects discovered and formally refuted.
3. **Zero forbidden trust leaks.** Every module in `Iter136Audited/` must compile cleanly under `leanprover/lean4:v4.36.0` with `autoImplicit = false`, zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
4. **No private metadata.** Never commit Drive Doc IDs, chat transcripts, local machine drive paths, or personal credentials.
5. **Author attribution.** Use `Alexander Stephen Donahue` (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`). Never assert an unformed corporate or LLC legal entity.
6. **Zero-friction workflow (R1–R3).** Commit and push verified changes straight to `main`; CI is informational.
