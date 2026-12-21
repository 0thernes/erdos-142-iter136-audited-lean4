# Erdős Problem #142 (Iterations 1–136): Forensic Audit & Audited Zero-Mathlib Lean 4.36.0 Suite

[![CI](https://github.com/0thernes/erdos-142-iter136-audited-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/0thernes/erdos-142-iter136-audited-lean4/actions/workflows/ci.yml) · **Lean `4.36.0` (Zero Mathlib)** · **Apache-2.0 / CC-BY-4.0** · **v1.0.0** · **ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)**

> **Honest Epistemic Status:** **[Erdős Problem #142](https://www.erdosproblems.com/142) remains OPEN worldwide.** Nothing in this repository proves an asymptotic formula for $r_k(N)$, clears external leaderboards, or certifies the unedited browser drafts (which compiled at **3/131** under Lean 4.36.0). This repository provides the complete, independent forensic audit and **131/131 compiler-verified** zero-Mathlib Lean 4.36.0 reconstruction (`4,885` public theorems, `123,453` lines, 0 `sorry`, 0 `native_decide`, 0 warnings), together with formal Lean 4 refutations of every mathematical defect discovered in the raw drafts.

## What Actually Happened in Iterations 1–136 (Forensic Verdict)

| Question | Verified Finding |
|---|---|
| Did the original browser drafts compile in Lean 4? | **No — only 3/131 compiled verbatim** (`M029`, `M071`, `M126`; 127 failed, 1 timed out). The original browser sandbox ran Python string checks (`assert "sorry" not in ...`) without executing `lean`. |
| Were the drafts mathematically worthless? | **No — 111/131 modules had mathematically sound theorem statements** (spanning Meshulam–Roth, Universal All-Odd-Prime Ellenberg–Gijswijt, $\mathbb{Z}[\zeta_5]$ & $\mathbb{Z}[\zeta_7]$ harmonic analysis, Gowers $U^k$ Generalized von Neumann inequalities, 2D symplectic duality, skew-symmetry annihilation, pure-integer all-$q$ Khintchine/Chang, Behrend/Rankin bounds, and finite-field barriers) that failed raw compilation primarily due to blind-written Lean 4 tactic syntax bugs. |
| Were genuine mathematical bugs hidden in the drafts? | **Yes — 22 modules had documented defects/gaps, including 13 mathematically false or contradictory original statements/premises** (`M023`, `M031`, `M033`, `M044`, `M049`, `M065`, `M066`, `M067`, `M074`, `M082`, `M086`, `M087`, `M099`), plus 3 unexpanded Python placeholders (`M013`, `M016`, `M032`) and 4 unfinished `sorry_*` placeholder drafts (`M031`, `M033`, `M037`). Every false statement is **formally refuted in Lean 4** and paired with an honestly repaired theorem. |
| What is verified in THIS repository? | **131/131 standalone zero-Mathlib Lean 4.36.0 modules (`4,885` public theorems, `123,453` lines)** passing `lake build`, `VerifyAxioms.lean`, `leanchecker --fresh`, 7 independent Python oracle families, and live negative tamper tests. |

## Verification Summary (Fresh Local & CI Replay)

- **Modules verified:** `131 / 131` (`Iter136Audited/M001.lean` – `M131.lean`, each standalone zero-import!)
- **Public theorems audited (`VerifyAxioms.lean`):** `4,885` total
  - `479` completely **axiom-free**
  - `2,444` strictly constructive **`[propext, Quot.sound]`** (zero `Classical.choice`)
  - `1,962` using **`[propext, Classical.choice, Quot.sound]`**
  - **`0`** forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom `axiom`)
- **Audit verdict breakdown:**
  - `VERIFIED_ORIGINAL_STATEMENTS`: **111**
  - `REVISED_DEFECT_REFUTED`: **13** (`M023`, `M031`, `M033`, `M044`, `M049`, `M065`, `M066`, `M067`, `M074`, `M082`, `M086`, `M087`, `M099`)
  - `EXPANDED_FROM_GENERATOR_AND_VERIFIED`: **3** (`M013` 22-set in $\mathbb{F}_7^2$, `M016` improved **110-point** 5-AP-free set in $\mathbb{F}_7^3$, `M032` exact 29-term mod-7 table)
  - `CONDITIONAL_IMPLICATION_VERIFIED`: **4** (`M116`, `M121`, `M126`, `M131`)

## Quickstart (Reproduce Everything From a Clean Clone)

```bash
git clone https://github.com/0thernes/erdos-142-iter136-audited-lean4.git
cd erdos-142-iter136-audited-lean4
python3 -I -B scripts/verify_all.py
lake env leanchecker --fresh Iter136Audited
```

## Key Documents & Artifacts

- [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md) — Complete 131-row statement fidelity & defect catalog
- [CLAIMS.md](CLAIMS.md) — Falsifiable claims ledger (Build Standard B04/B05)
- [LIMITATIONS.md](LIMITATIONS.md) — Proof boundaries & honest epistemic disclaimers
- [REPLICATION.md](REPLICATION.md) — Clean-clone reproduction instructions
- [paper/main.tex](paper/main.tex) & [dist/Donahue_2026_erdos142_iter136_audited_lean4.pdf](dist/Donahue_2026_erdos142_iter136_audited_lean4.pdf) — Publication-grade AMS-LaTeX forensic monograph
- [audit/MASTER_AUDIT.json](audit/MASTER_AUDIT.json) & [AXIOMS_SUMMARY.json](AXIOMS_SUMMARY.json) — Machine-readable audit telemetry

## Author & AI-Assistance Disclosure

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
- **AI Disclosure:** Original exploratory research drafts (Iterations 1–136) were generated with AI assistance (Gemini); independent forensic auditing, Lean 4.36.0 proof reconstruction, defect refutations, and oracle verification were carried out with AI assistance and verified mechanically by the Lean 4.36.0 kernel, `leanchecker`, and independent Python oracles. This work is not peer reviewed.
