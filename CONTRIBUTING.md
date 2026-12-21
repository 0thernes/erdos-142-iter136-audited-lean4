# Contributing

Contributions, independent Lean kernel replays, counterexamples, and mathematical corrections are welcome.

## Standards
1. All Lean 4 modules must build cleanly under `leanprover/lean4:v4.36.0` with `autoImplicit = false`, zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
2. Every theorem added or modified must include an entry in `STATEMENT_FIDELITY.md` and `CLAIMS.md` with explicit scope and non-vacuity checks.
3. Never commit private transcripts, Drive Doc IDs, local machine drive paths, or unverified claims.
