# Replication Protocol

## Requirements

- **OS:** Windows, Linux, or macOS.
- **Lean 4:** Pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`). **Zero Mathlib dependency** — builds offline after Lean 4.36.0 is installed.
- **Python:** Python 3.10+ (standard library only).
- **LaTeX (optional, for PDF rebuild):** Tectonic 0.15+ (`tectonic -X compile paper/main.tex --outdir paper/build`).

## One-Command Clean-Clone Verification

```bash
git clone https://github.com/0thernes/erdos-142-iter136-audited-lean4.git
cd erdos-142-iter136-audited-lean4
python3 -I -B scripts/verify_all.py
lake env leanchecker --fresh Iter136Audited
sha256sum -c CHECKSUMS.sha256
```

## Standalone Single-Module Verification

Every module `Iter136Audited/M001.lean` through `Iter136Audited/M131.lean` has **zero `import` statements** and compiles standalone:

```bash
lean -j1 -M2048 -DElab.async=false Iter136Audited/M034.lean
python3 -I -B scripts/check_module.py Iter136Audited/M034.lean
```

## Expected Results

| Check | Expected Output |
|---|---|
| `lake build` | Exit 0 across all 131 modules (`Iter136Audited.M001`–`M131`) + `VerifyAxioms` |
| `VerifyAxioms.lean` | `4,885` public theorems audited; strictly subset of `[propext, Classical.choice, Quot.sound]`; 0 forbidden axioms |
| `scripts/verify_all.py` | Exit 0 (`ALL VERIFICATION LAYERS PASSED.`), including 7 Python oracle families and 2/2 live tamper rejections |
| `lake env leanchecker --fresh Iter136Audited` | Exit 0 |
