# Changelog

## [1.0.0] - 2026-12-21

### Added
- Audited and formally kernel-verified all **131/131** zero-Mathlib Lean 4.36.0 modules (`Iter136Audited/M001.lean`–`M131.lean`, `123,453` lines, `4,885` public theorems, 0 warnings, 0 `sorry`, 0 `native_decide`).
- Formal Lean 4 refutations and repaired theorems for all **13** mathematically false/contradictory raw draft statements (`M023`, `M031`, `M033`, `M044`, `M049`, `M065`, `M066`, `M067`, `M074`, `M082`, `M086`, `M087`, `M099`) and explicit documentation of all **22** flagged draft modules.
- Expanded and kernel-verified the 3 unexpanded generator placeholders (`M013` 22-set in $\mathbb{F}_7^2$, `M016` improved 110-point 5-AP-free witness in $\mathbb{F}_7^3$, `M032` exact 29-term mod-7 polynomial table).
- Added full 6-layer verification harness (`scripts/verify_all.py`, `scripts/check_module.py`, `VerifyAxioms.lean`), Build Standard v1.2.0 documentation (`STATEMENT_FIDELITY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `repo.yaml`), AMS-LaTeX forensic monograph, and GitHub Actions CI.
