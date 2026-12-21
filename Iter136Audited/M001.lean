set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M001 — Exact Degree-4 SOS Integrality-Gap Certificates on `F_3^d` and `F_5^inf`

- **Original atlas filename:** `SOS_IntegralityGap_F3_F5.lean`
- **Namespace:** `Erdos142.SOSBarrier`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `B_NewTheorem`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely because the seven `Fin 16` SA4 non-negativity proofs invoked the
Mathlib-only tactic `interval_cases`. No mathematical defects were found in any of
the 21 original theorem statements. All 21 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by three
supplementary algebraic sanity theorems confirming SA4 probability normalization
(`f3_sa4_atom_sum_eq_one`, `f5_sa4_atom_sum_eq_one`) and global strict monotonicity
of the scaled `F_5^inf` boundary cubic (`f5_cubic_strict_mono`).

**Exact formal boundary:** This module machine-checks (1) the exact inclusion-exclusion
SA4 atomic non-negativity and normalization for the `F_3^d` cap-set pseudo-moment
`(1, 1/3, 1/9, 0, 1/27, 0, 1/54, 1/81)` (scaled by 162) and the `F_5^inf` 4-AP witness
`(alpha = 17/40, t = 187/3200, q = 243797/7168000)` (scaled by `71,680,000`);
(2) exact integer sum-of-squares factorizations and all-dimension PSD bounds for the
explicitly presented cleared-denominator `3 x 3` Fourier blocks `Q_B0_F3` (`N >= 9`)
and `Q_B1_F3` (`M >= 3`), together with the three scalar irrep signs/identities
(`N >= 27`); and (3) the `F_5^inf` scalar irrep identity/positivity, strict positivity
of the cleared-denominator `2 x 2` principal minor at `alpha = 17/40`, and the unique
real-root sign-change bracket `(0.425859, 0.425860)` for `200*a^3 - 160*a^2 + 53*a - 9`.
The representation-theoretic block-diagonalization mapping the full `AGL(d, p)`-invariant
degree-4 SOS moment matrix onto these explicit blocks is external to this Lean file.
-/

namespace Erdos142.SOSBarrier


/-! ### Elementary Zero-Mathlib Helpers over `Int` -/


theorem sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega


theorem mul_sq_nonneg {c x : Int} (hc : 0 <= c) : 0 <= c * (x * x) :=
  Int.mul_nonneg hc (sq_nonneg x)


/-! ============================================================================
    THEOREM 1: EXACT 1/3 DEGREE-4 SOS INTEGRALITY GAP FOR CAP SETS IN F_3^d
    ============================================================================ -/


section CapSetF3


/-- Exact rational pseudo-moment scaled by 162:
    `(1, 1/3, 1/9, 0, 1/27, 0, 1/54, 1/81) * 162 = (162, 54, 18, 0, 6, 0, 3, 2)`. -/
def ONE  : Int := 162
def PT   : Int := 54
def PR   : Int := 18
def T3C  : Int := 0
def T3N  : Int := 6
def Q43C : Int := 0
def Q42  : Int := 3
def Q43  : Int := 2


/-- Inclusion-exclusion atomic probability (scaled by 162) for a 4-tuple with
    triple moments `(t0, t1, t2, t3)` (indexed by omitted element) and quad moment `q`. -/
def sa4Atom (t0 t1 t2 t3 q : Int) (mask : Nat) : Int :=
  match mask with
  | 0  => ONE - 4 * PT + 6 * PR - (t0 + t1 + t2 + t3) + q  -- P(0,0,0,0)
  | 1  => PT - 3 * PR + (t1 + t2 + t3) - q                  -- P(1,0,0,0)
  | 2  => PT - 3 * PR + (t0 + t2 + t3) - q                  -- P(0,1,0,0)
  | 3  => PR - (t2 + t3) + q                                -- P(1,1,0,0)
  | 4  => PT - 3 * PR + (t0 + t1 + t3) - q                  -- P(0,0,1,0)
  | 5  => PR - (t1 + t3) + q                                -- P(1,0,1,0)
  | 6  => PR - (t0 + t3) + q                                -- P(0,1,1,0)
  | 7  => t3 - q                                            -- P(1,1,1,0)
  | 8  => PT - 3 * PR + (t0 + t1 + t2) - q                  -- P(0,0,0,1)
  | 9  => PR - (t1 + t2) + q                                -- P(1,0,0,1)
  | 10 => PR - (t0 + t2) + q                                -- P(0,1,0,1)
  | 11 => t2 - q                                            -- P(1,1,0,1)
  | 12 => PR - (t0 + t1) + q                                -- P(0,0,1,1)
  | 13 => t1 - q                                            -- P(1,0,1,1)
  | 14 => t0 - q                                            -- P(0,1,1,1)
  | _  => q                                                 -- P(1,1,1,1)


/-- Normalization check: the 16 SA4 atomic probabilities sum identically to `ONE = 162`. -/
theorem f3_sa4_atom_sum_eq_one (t0 t1 t2 t3 q : Int) :
    sa4Atom t0 t1 t2 t3 q 0 + sa4Atom t0 t1 t2 t3 q 1 +
    sa4Atom t0 t1 t2 t3 q 2 + sa4Atom t0 t1 t2 t3 q 3 +
    sa4Atom t0 t1 t2 t3 q 4 + sa4Atom t0 t1 t2 t3 q 5 +
    sa4Atom t0 t1 t2 t3 q 6 + sa4Atom t0 t1 t2 t3 q 7 +
    sa4Atom t0 t1 t2 t3 q 8 + sa4Atom t0 t1 t2 t3 q 9 +
    sa4Atom t0 t1 t2 t3 q 10 + sa4Atom t0 t1 t2 t3 q 11 +
    sa4Atom t0 t1 t2 t3 q 12 + sa4Atom t0 t1 t2 t3 q 13 +
    sa4Atom t0 t1 t2 t3 q 14 + sa4Atom t0 t1 t2 t3 q 15 = ONE := by
  simp only [sa4Atom]
  omega


/-- All 16 SA4 atomic probabilities on `4_3col` (1 collinear triple, 3 non-collinear) are >= 0. -/
theorem f3_sa4_4_3col_nonneg : ∀ m : Fin 16, 0 <= sa4Atom T3C T3N T3N T3N Q43C m.val := by
  decide


/-- All 16 SA4 atomic probabilities on `4_2d` (coplanar 4-cap) are >= 0. -/
theorem f3_sa4_4_2d_nonneg : ∀ m : Fin 16, 0 <= sa4Atom T3N T3N T3N T3N Q42 m.val := by
  decide


/-- All 16 SA4 atomic probabilities on `4_3d` (3D 4-cap) are >= 0. -/
theorem f3_sa4_4_3d_nonneg : ∀ m : Fin 16, 0 <= sa4Atom T3N T3N T3N T3N Q43 m.val := by
  decide


/-- Scalar Irrep 2: `162 * B0_nt(N) = (18 + (N-3)*3) - (24 + 3 + (N-9)*2) = N > 0` for `N >= 27`. -/
theorem f3_B0_nt_pos (N : Int) (hN : 27 <= N) :
    0 < (PR + (N - 3) * Q42) - (4 * T3N + Q42 + (N - 9) * Q43) := by
  simp only [PR, T3N, Q42, Q43]
  omega


/-- Scalar Irrep 4: `162 * B1_0_nt = (18 - 9) - (24 + 3 - 18) = 0` identically. -/
theorem f3_B1_0_nt_eq_zero :
    (PR - 3 * Q42) - (4 * T3N + Q42 - 9 * Q43) = 0 := by
  decide


/-- Scalar Irrep 5: `162 * B1_chi = 18 - (6 + 3) = 9 > 0` identically (`= 1/18` unscaled). -/
theorem f3_B1_chi_pos : 0 < PR - (T3N + Q42) := by
  decide


/-- Cleared-denominator quadratic form `324 * N * (N - 1) * (u^T B0_rat(N) u)`
    for the normalized 3x3 `k = 0` Fourier block of `M_2` on `F_3^d` (`N = 3^d`). -/
def Q_B0_F3 (N u0 u1 u2 : Int) : Int :=
    (324 * N * N - 324 * N) * (u0 * u0)
  + 2 * (108 * N * N - 108 * N) * (u0 * u1)
  + 2 * (36 * N * N - 36 * N) * (u0 * u2)
  + (36 * N * N + 36 * N - 72) * (u1 * u1)
  + 2 * (12 * N * N + 24 * N - 36) * (u1 * u2)
  + (4 * N * N + 18 * N - 18) * (u2 * u2)


/-- Exact 3-square LDL^T identity for `Q_B0_F3(N; u0, u1, u2)` valid for ALL integers `N, u0, u1, u2`. -/
theorem f3_B0_sos_identity (N u0 u1 u2 : Int) :
    Q_B0_F3 N u0 u1 u2 =
      4 * N * (N - 1) * ((9 * u0 + 3 * u1 + u2) * (9 * u0 + 3 * u1 + u2))
    + 18 * (N - 1) * ((2 * u1 + u2) * (2 * u1 + u2))
    + 4 * N * (u2 * u2) := by
  unfold Q_B0_F3
  grind


/-- Exact PSD proof for the 3x3 `k = 0` block `B0_rat(N)` for ALL finite dimensions `d >= 2` (`N >= 9`). -/
theorem f3_B0_psd (N u0 u1 u2 : Int) (hN : 9 <= N) : 0 <= Q_B0_F3 N u0 u1 u2 := by
  rw [f3_B0_sos_identity]
  have h1 : 0 <= 4 * N * (N - 1) := by
    have ha : 0 <= 4 * N := by omega
    have hb : 0 <= N - 1 := by omega
    exact Int.mul_nonneg ha hb
  have h2 : 0 <= 18 * (N - 1) := by omega
  have h3 : 0 <= 4 * N := by omega
  have t1 := mul_sq_nonneg (x := 9 * u0 + 3 * u1 + u2) h1
  have t2 := mul_sq_nonneg (x := 2 * u1 + u2) h2
  have t3 := mul_sq_nonneg (x := u2) h3
  omega


/-- Cleared-denominator quadratic form `18 * M * (u^T B1_rat(M) u)`
    for the unitary-rotated 3x3 `k = (1, 0, ..., 0)` Fourier block of `M_2` on `F_3^d` (`M = 3^{d-1}`). -/
def Q_B1_F3 (M u0 u1 u2 : Int) : Int :=
    (4 * M) * (u0 * u0)
  + 2 * (2 * M) * (u0 * u1)
  + 2 * (-2 * M) * (u0 * u2)
  + M * (u1 * u1)
  + 2 * (-M) * (u1 * u2)
  + (M + 1) * (u2 * u2)


/-- Exact 2-square rank-1 + diagonal identity for `Q_B1_F3(M; u0, u1, u2)`. -/
theorem f3_B1_sos_identity (M u0 u1 u2 : Int) :
    Q_B1_F3 M u0 u1 u2 =
      M * ((2 * u0 + u1 - u2) * (2 * u0 + u1 - u2)) + (u2 * u2) := by
  unfold Q_B1_F3
  grind


/-- Exact PSD proof for the 3x3 `k != 0` block `B1_rat(M)` for ALL finite dimensions `d >= 2` (`M >= 3`). -/
theorem f3_B1_psd (M u0 u1 u2 : Int) (hM : 3 <= M) : 0 <= Q_B1_F3 M u0 u1 u2 := by
  rw [f3_B1_sos_identity]
  have hM0 : 0 <= M := by omega
  have t1 := mul_sq_nonneg (x := 2 * u0 + u1 - u2) hM0
  have t2 := sq_nonneg u2
  omega


end CapSetF3


/-! ============================================================================
    THEOREM 2: EXACT 4-AP DEGREE-4 SOS INTEGRALITY GAP IN F_5^inf
               (Rational Witness alpha = 17/40 = 0.425 & Cubic Minimal Poly)
    ============================================================================ -/


section FourAPF5


/-- Cleared-denominator exact rational witness at `alpha = 17/40 = 0.425`,
    `t = 187/3200`, `q = 243797/7168000`, scaled by `D = 71,680,000`:
      `D_ONE  = 71,680,000`
      `D_A    = 30,464,000  (= 17/40 * D)`
      `D_A2   = 12,947,200  (= a^2 * D)`
      `D_T    =  4,188,800  (= 187/3200 * D)`
      `D_A3   =  5,502,560  (= a^3 * D)`
      `D_AT   =  1,780,240  (= a * t * D)`
      `D_A4   =  2,338,588  (= a^4 * D)`
      `D_Q    =  2,437,970  (= 243797/7168000 * D)` -/
def D_ONE : Int := 71680000
def D_A   : Int := 30464000
def D_A2  : Int := 12947200
def D_T   : Int :=  4188800
def D_A3  : Int :=  5502560
def D_AT  : Int :=  1780240
def D_A4  : Int :=  2338588
def D_Q   : Int :=  2437970


/-- Exact consistency of scaled powers (verified over exact `Int`). -/
theorem f5_witness_powers :
    40 * D_A = 17 * D_ONE ∧
    40 * D_A2 = 17 * D_A ∧
    40 * D_A3 = 17 * D_A2 ∧
    40 * D_A4 = 17 * D_A3 ∧
    40 * D_AT = 17 * D_T ∧
    3200 * D_T = 187 * D_ONE ∧
    7168000 * D_Q = 243797 * D_ONE := by
  decide


/-- Exact scalar identity `B1_0_sym = 0`:
    `28*q = a^2 - 8*a^3 + 50*a^4 + 6*t - 24*a*t`. -/
theorem f5_B1_0_sym_eq_zero :
    28 * D_Q = D_A2 - 8 * D_A3 + 50 * D_A4 + 6 * D_T - 24 * D_AT := by
  decide


/-- Exact scalar strict positivity `B0_sym / N = 2*(q - a^4) > 0` and `B1_0_anti = a^2 - 2*t > 0`. -/
theorem f5_scalar_irreps_pos : D_A4 < D_Q ∧ 2 * D_T < D_A2 := by
  decide


/-- Exact strict positivity of the normalized `B1_triv` principal 2x2 minor (after factoring `phi^2`):
    `(a - a^2) * (a^3 - 2*a*t + q) - (a^2 - t)^2 > 0`. -/
theorem f5_minor02_strict_pos :
    (D_A2 - D_T) * (D_A2 - D_T) < (D_A - D_A2) * (D_A3 - 2 * D_AT + D_Q) := by
  decide


/-- Exact SA4 inclusion-exclusion atomic check on `F_5^inf` scaled by `D = 71,680,000`. -/
def f5Sa4Atom (t0 t1 t2 t3 q : Int) (mask : Nat) : Int :=
  match mask with
  | 0  => D_ONE - 4 * D_A + 6 * D_A2 - (t0 + t1 + t2 + t3) + q
  | 1  => D_A - 3 * D_A2 + (t1 + t2 + t3) - q
  | 2  => D_A - 3 * D_A2 + (t0 + t2 + t3) - q
  | 3  => D_A2 - (t2 + t3) + q
  | 4  => D_A - 3 * D_A2 + (t0 + t1 + t3) - q
  | 5  => D_A2 - (t1 + t3) + q
  | 6  => D_A2 - (t0 + t3) + q
  | 7  => t3 - q
  | 8  => D_A - 3 * D_A2 + (t0 + t1 + t2) - q
  | 9  => D_A2 - (t1 + t2) + q
  | 10 => D_A2 - (t0 + t2) + q
  | 11 => t2 - q
  | 12 => D_A2 - (t0 + t1) + q
  | 13 => t1 - q
  | 14 => t0 - q
  | _  => q


/-- Normalization check: the 16 `F_5` SA4 atomic probabilities sum identically to `D_ONE`. -/
theorem f5_sa4_atom_sum_eq_one (t0 t1 t2 t3 q : Int) :
    f5Sa4Atom t0 t1 t2 t3 q 0 + f5Sa4Atom t0 t1 t2 t3 q 1 +
    f5Sa4Atom t0 t1 t2 t3 q 2 + f5Sa4Atom t0 t1 t2 t3 q 3 +
    f5Sa4Atom t0 t1 t2 t3 q 4 + f5Sa4Atom t0 t1 t2 t3 q 5 +
    f5Sa4Atom t0 t1 t2 t3 q 6 + f5Sa4Atom t0 t1 t2 t3 q 7 +
    f5Sa4Atom t0 t1 t2 t3 q 8 + f5Sa4Atom t0 t1 t2 t3 q 9 +
    f5Sa4Atom t0 t1 t2 t3 q 10 + f5Sa4Atom t0 t1 t2 t3 q 11 +
    f5Sa4Atom t0 t1 t2 t3 q 12 + f5Sa4Atom t0 t1 t2 t3 q 13 +
    f5Sa4Atom t0 t1 t2 t3 q 14 + f5Sa4Atom t0 t1 t2 t3 q 15 = D_ONE := by
  simp only [f5Sa4Atom]
  omega


theorem f5_sa4_4col_nonneg : ∀ m : Fin 16, 0 <= f5Sa4Atom D_T D_T D_T D_T 0 m.val := by
  decide


theorem f5_sa4_4_3col_nonneg : ∀ m : Fin 16, 0 <= f5Sa4Atom D_T D_A3 D_A3 D_A3 D_AT m.val := by
  decide


theorem f5_sa4_4_gen_nonneg : ∀ m : Fin 16, 0 <= f5Sa4Atom D_A3 D_A3 D_A3 D_A3 D_Q m.val := by
  decide


theorem f5_sa4_4_3d_nonneg : ∀ m : Fin 16, 0 <= f5Sa4Atom D_A3 D_A3 D_A3 D_A3 D_A4 m.val := by
  decide


/-- Exact cubic polynomial `P(a) = 200*a^3 - 160*a^2 + 53*a - 9` defining `alpha_inf(F_5^inf, 4-AP)`,
    evaluated at rational `x = num / 10^6` (scaled by `10^18`). -/
def cubicF5Scaled (num : Int) : Int :=
  200 * num * num * num
  - 160 * 1000000 * num * num
  + 53 * 1000000000000 * num
  - 9 * 1000000000000000000


/-- Exact sign-change bracket pinning the real root `alpha_inf` in `(0.425859, 0.425860)`:
    `P(0.425859) < 0 < P(0.425860)`. -/
theorem f5_alpha_inf_cubic_bracket :
    cubicF5Scaled 425859 < 0 ∧ 0 < cubicF5Scaled 425860 := by
  decide


/-- Global strict monotonicity of `cubicF5Scaled` over `Int`, establishing uniqueness of the
    real root bracketed by `f5_alpha_inf_cubic_bracket`. -/
theorem f5_cubic_strict_mono (x y : Int) (hxy : x < y) :
    cubicF5Scaled x < cubicF5Scaled y := by
  let S : Int := 1000000
  let q : Int := 200 * (y * y + x * y + x * x) - 160 * S * (y + x) + 53 * S * S
  have hdiff : cubicF5Scaled y - cubicF5Scaled x = (y - x) * q := by
    simp only [cubicF5Scaled, q, S]
    grind
  have hq3 : 3 * q =
      2 * ((15 * (y + x) - 8 * S) * (15 * (y + x) - 8 * S))
    + 150 * ((y - x) * (y - x))
    + 31 * S * S := by
    simp only [q, S]
    grind
  have ht1 : 0 <= 2 * ((15 * (y + x) - 8 * S) * (15 * (y + x) - 8 * S)) :=
    mul_sq_nonneg (c := 2) (by omega)
  have ht2 : 0 <= 150 * ((y - x) * (y - x)) :=
    mul_sq_nonneg (c := 150) (by omega)
  have hq_pos : 0 < q := by
    have hS : 0 < 31 * S * S := by decide
    omega
  have hdy : 0 < y - x := by omega
  have hprod : 0 < (y - x) * q := Int.mul_pos hdy hq_pos
  omega


end FourAPF5


end Erdos142.SOSBarrier
