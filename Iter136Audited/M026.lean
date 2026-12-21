set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M026 — Universal Odd-Prime Degree-4 SOS / SA4 Pseudo-Moment Certificate Family

- **Original atlas filename:** `Universal_Fp_SOS4_Theorem.lean`
- **Namespace:** `Erdos142.UniversalFpSOS4`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `B_NewTheorem`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to tactic/elaboration defects: (1) `unfold D_u A_u QA_u` left
the internal `let a := A_u p r` inside `QA_u` un-reduced (and `A_u` un-unfolded inside
`QA_u`), causing `rw` and `grind` failures in `univ_sa4_atoms_pos`, `univ_B1_triv_psd`,
and `univ_B1line_B1chi_psd`; (2) `Int.mul_pos` in `univ_B1_triv_psd` mismatched Lean's
left-associative multiplication `((p - 1) * (p - 1) * (p - 1) * (p - 1))`; and
(3) two `rw` patterns in `univ_B1line_B1chi_psd` mismatched `D * D * A * A` vs.
`D * D * (A * A)`. No mathematical defects were found in any of the 10 original theorem
statements. All 10 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by five supplementary sanity/strengthening
theorems (`M3_null_vector_zero`, `nonvacuity_M3_psd_of_top2x2`,
`univ_sa4_all16_atoms_pos_and_sum`, `univ_B1_triv_rank1_sos`, and
`univ_B1chi_exact_ratio`).

**Exact formal boundary:** For all integers `p >= 3` and `2 <= r <= p - 1` (intended for
odd primes `p` and forbidden `(r + 1)`-point line patterns in `F_p^d`, such as cap sets
at `(p, r) = (3, 2)`, 4-AP-free sets at `(5, 3)`, and 5-AP-free sets at `(7, 4)`), this
module machine-checks:
1. Universal rank-2 collapse (`M3_qform_collapse_2x2`, `M3_null_vector_zero`) and
   2x2-minor PSD sufficiency (`M3_psd_of_top2x2`) for the cleared-denominator 3x3
   quadratic form `qformM3`.
2. Exact positivity, normalization (`P0 + P1 + Pr = p * r`), and matching of the first
   four falling-factorial collinear line moments (`univ_line_probs_valid`) for the
   `{0, r - 1, r}` line-intersection distribution at density `a = (r - 1) / p`.
3. Strict positivity and `D_u^4`-normalization of all 16 inclusion-exclusion SA4 atomic
   probabilities on a generic non-collinear 4-orbit (`univ_sa4_atoms_pos` and
   `univ_sa4_all16_atoms_pos_and_sum`, scaled by `D_u(p)^4 = p^4 * (p - 1)^4`). Note
   that collinear 4-tuples have zero all-4-in-S probability whenever `r <= 3` (which is
   required for `(r + 1)`-AP-freeness) and are governed by the `{0, r - 1, r}` line
   distribution rather than the generic 4-orbit.
4. Exact rank-1 collapse (`m01^2 = m00 * m11`) and global PSD of `qformM3`
   (`univ_B1_triv_psd`, `univ_B1_triv_rank1_sos`), the exact `B1_0_line` zero row-sum
   identity and strict positivity of the two `B1_chi` spectral quantities with exact
   ratio `1 / (p - 1)` (`univ_B1line_B1chi_psd`, `univ_B1chi_exact_ratio`), and the
   concrete corollaries at `(3, 2)`, `(5, 3)`, and `(7, 4)`.

The `AGL(d, p)` representation-theoretic block-diagonalization mapping the full degree-4
SOS moment matrix onto these explicit cleared-denominator blocks, as well as the
3-collinear-plus-1-outside 4-orbit SA4 check, are external to this Lean file.
-/

namespace Erdos142.UniversalFpSOS4

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-! ### Part 1: Universal Prime-p Rank-2 Collapse of `B1_triv` (`3 x 3` Core `M3`) -/

def m00 (D A : Int) : Int := D * D * D * A - D * D * A * A

def m01 (p D A X3 : Int) : Int :=
  2 * D * D * A * A + (p - 2) * D * X3 - p * D * A * A * A

def m02 (D A X3 : Int) : Int := D * D * A * A - D * X3

def m11 (p D A X3 QA : Int) : Int :=
  4 * D * A * A * A + 4 * (p - 2) * A * X3 + (p - 2) * (p - 2) * QA - p * p * A * A * A * A

def m12 (p D A X3 QA : Int) : Int :=
  2 * D * A * A * A + (p - 4) * A * X3 - (p - 2) * QA

def m22 (D A X3 QA : Int) : Int := D * A * A * A - 2 * A * X3 + QA

def qformM3 (p D A X3 QA z0 z1 z2 : Int) : Int :=
  m00 D A * (z0 * z0) + m11 p D A X3 QA * (z1 * z1) + m22 D A X3 QA * (z2 * z2) +
  2 * m01 p D A X3 * (z0 * z1) + 2 * m02 D A X3 * (z0 * z2) + 2 * m12 p D A X3 QA * (z1 * z2)

theorem M3_qform_collapse_2x2 (p D A X3 QA z0 z1 z2 : Int) :
    let s := (p - 2) * D
    let u0 := s * z0 + p * A * z2
    let u1 := s * z1 - D * z2
    (s * s) * qformM3 p D A X3 QA z0 z1 z2 =
      m00 D A * (u0 * u0) + 2 * m01 p D A X3 * (u0 * u1) + m11 p D A X3 QA * (u1 * u1) := by
  dsimp only
  unfold qformM3 m00 m01 m02 m11 m12 m22
  grind

/-- Exact universal kernel vector `(-p * A, D, (p - 2) * D)` witnessing the rank-2 collapse
    of `qformM3` for all integers `p, D, A, X3, QA`. -/
theorem M3_null_vector_zero (p D A X3 QA : Int) :
    qformM3 p D A X3 QA (-p * A) D ((p - 2) * D) = 0 := by
  unfold qformM3 m00 m01 m02 m11 m12 m22
  grind

theorem M3_psd_of_top2x2 (p D A X3 QA : Int)
    (hs : 0 < (p - 2) * D)
    (h00 : 0 < m00 D A)
    (hdet : m01 p D A X3 * m01 p D A X3 <= m00 D A * m11 p D A X3 QA) :
    ∀ z0 z1 z2 : Int, 0 <= qformM3 p D A X3 QA z0 z1 z2 := by
  intro z0 z1 z2
  let s := (p - 2) * D
  let u0 := s * z0 + p * A * z2
  let u1 := s * z1 - D * z2
  have hcol := M3_qform_collapse_2x2 p D A X3 QA z0 z1 z2
  dsimp only at hcol
  have hsq_id :
      m00 D A * (m00 D A * (u0 * u0) + 2 * m01 p D A X3 * (u0 * u1) + m11 p D A X3 QA * (u1 * u1)) =
      (m00 D A * u0 + m01 p D A X3 * u1) * (m00 D A * u0 + m01 p D A X3 * u1) +
      (m00 D A * m11 p D A X3 QA - m01 p D A X3 * m01 p D A X3) * (u1 * u1) := by grind
  have hnn1 : 0 <= (m00 D A * u0 + m01 p D A X3 * u1) * (m00 D A * u0 + m01 p D A X3 * u1) :=
    int_sq_nonneg _
  have hnn2 : 0 <= (m00 D A * m11 p D A X3 QA - m01 p D A X3 * m01 p D A X3) * (u1 * u1) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg u1)
  have hprod_nn : 0 <= (m00 D A * (s * s)) * qformM3 p D A X3 QA z0 z1 z2 := by
    have hre : (m00 D A * (s * s)) * qformM3 p D A X3 QA z0 z1 z2 =
               m00 D A * ((s * s) * qformM3 p D A X3 QA z0 z1 z2) := by grind
    rw [hre, hcol, hsq_id]
    omega
  have hfac_pos : 0 < m00 D A * (s * s) := Int.mul_pos h00 (Int.mul_pos hs hs)
  by_cases hge : 0 <= qformM3 p D A X3 QA z0 z1 z2
  · exact hge
  · exfalso
    have hlt : qformM3 p D A X3 QA z0 z1 z2 < 0 := by omega
    have hm := Int.mul_neg_of_pos_of_neg hfac_pos hlt
    omega

/-- Non-vacuity witness for `M3_psd_of_top2x2` at the `(p, r) = (3, 2)` parameters
    `(D = 6, A = 2, X3 = 0, QA = 24)`. -/
theorem nonvacuity_M3_psd_of_top2x2 :
    0 < (3 - 2) * (6 : Int) ∧
    0 < m00 6 2 ∧
    m01 3 6 2 0 * m01 3 6 2 0 <= m00 6 2 * m11 3 6 2 0 24 := by
  decide

/-! ### Part 2: Universal Closed-Form `{0, r-1, r}` Pseudo-Moments at `alpha = (r - 1) / p` -/

/-- Common base denominator `D_u(p) = p * (p - 1)`:
    - `A_u  = (r - 1) * (p - 1)`                            (`A_u / D_u = (r - 1) / p`)
    - `X3_u = p * (p - 1)^2 * (r - 1)^2 * (r - 2)`          (`X3_u / D_u^3 = (r-1)^2*(r-2) / (p^2*(p-1))`)
    - `QA_u = A_u^4 + (p - 1)^2 * (r - 1)^3 * (p - r + 1)`  (`QA_u / D_u^4 = a^4 + (r-1)^3*(p-r+1)/(p^4*(p-1)^2)`). -/
def D_u (p : Int) : Int := p * (p - 1)

def A_u (p r : Int) : Int := (r - 1) * (p - 1)

def X3_u (p r : Int) : Int := p * (p - 1) * (p - 1) * (r - 1) * (r - 1) * (r - 2)

def QA_u (p r : Int) : Int :=
  let a := A_u p r
  (a * a) * (a * a) + (p - 1) * (p - 1) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1)

/-- **THEOREM 1 (VALID `{0, r-1, r}` LINE PROBABILITY DISTRIBUTION & EXACT MARGINALS 1, 2, 3, 4)**:
    Scaled by `p * r > 0`:
      `P0 = p - r + 1 > 0`, `P1 = r * (r - 1) > 0`, `Pr = (r - 1) * (p - r + 1) > 0`.
    Proves exact sum `= p * r` and exact matching of all 4 collinear falling moments (`k = 1, 2, 3, 4`). -/
theorem univ_line_probs_valid (p r : Int) (hp : 3 <= p) (hr1 : 2 <= r) (hr2 : r <= p - 1) :
    let P0 := p - r + 1
    let P1 := r * (r - 1)
    let Pr := (r - 1) * (p - r + 1)
    0 < P0 ∧ 0 < P1 ∧ 0 < Pr ∧
    P0 + P1 + Pr = p * r ∧
    -- Marginal 1: `(r-1)*P1 + r*Pr = p * r * (r - 1)` (gives `a = (r - 1)/p`)
    (r - 1) * P1 + r * Pr = p * r * (r - 1) ∧
    -- Marginal 2: `(r-1)*(r-2)*P1 + r*(r-1)*Pr = r * (p - 1) * (r - 1)^2` (gives `x_2 = a^2`)
    (r - 1) * (r - 2) * P1 + r * (r - 1) * Pr = r * (p - 1) * ((r - 1) * (r - 1)) ∧
    -- Marginal 3: `(r-1)*(r-2)*(r-3)*P1 + r*(r-1)*(r-2)*Pr = r * (p - 2) * (r - 1)^2 * (r - 2)`
    (r - 1) * (r - 2) * (r - 3) * P1 + r * (r - 1) * (r - 2) * Pr =
      r * (p - 2) * ((r - 1) * (r - 1) * (r - 2)) ∧
    -- Marginal 4: `(r-1)*(r-2)*(r-3)*(r-4)*P1 + r*(r-1)*(r-2)*(r-3)*Pr = r * (p - 3) * (r - 1)^2 * (r - 2) * (r - 3)`
    (r - 1) * (r - 2) * (r - 3) * (r - 4) * P1 + r * (r - 1) * (r - 2) * (r - 3) * Pr =
      r * (p - 3) * ((r - 1) * (r - 1) * (r - 2) * (r - 3)) := by
  let _ := hp
  dsimp only
  refine ⟨by omega, Int.mul_pos (by omega) (by omega), Int.mul_pos (by omega) (by omega),
          by grind, by grind, by grind, by grind, by grind⟩

/-- **THEOREM 2 (GENERIC 4-ORBIT SA4 ATOMIC POSITIVITY)**:
    Scaled by `D_u(p)^4 = p^4 * (p - 1)^4 > 0`:
      - `eps = QA_u - A_u^4 > 0`
      - `atom3 = A_u^3 * (D_u - A_u) - (QA_u - A_u^4) > 0`
      - `atom1 = A_u * (D_u - A_u)^3 - (QA_u - A_u^4) > 0`.
    Since even-weight generic 4-orbit atoms add `+ eps` to non-negative products,
    all 16 atomic probabilities on a generic (no-3-collinear) 4-orbit are strictly positive. -/
theorem univ_sa4_atoms_pos (p r : Int) (hp : 3 <= p) (hr1 : 2 <= r) (hr2 : r <= p - 1) :
    let D := D_u p
    let A := A_u p r
    let Q := QA_u p r
    let eps := Q - (A * A) * (A * A)
    0 < eps ∧
    0 < (A * A * A) * (D - A) - eps ∧
    0 < A * ((D - A) * (D - A) * (D - A)) - eps := by
  dsimp only
  simp only [D_u, QA_u, A_u]
  have hrm1 : 0 < r - 1 := by omega
  have hpm1 : 0 < p - 1 := by omega
  have hpm2 : 0 < p - 2 := by omega
  have hpr : 0 < p - r := by omega
  have hpr1 : 0 < p - r + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hfac :
        ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) +
          (p - 1) * (p - 1) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1) -
        ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) =
        (p - 1) * (p - 1) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1) := by grind
    rw [hfac]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos hpm1 hpm1) (Int.mul_pos (Int.mul_pos hrm1 hrm1) hrm1)) hpr1
  · have hid3 :
        ((r - 1) * (p - 1) * ((r - 1) * (p - 1)) * ((r - 1) * (p - 1))) * (p * (p - 1) - (r - 1) * (p - 1)) -
        (((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) +
          (p - 1) * (p - 1) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1) -
          ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1)))) =
        p * (p - 2) * ((p - 1) * (p - 1)) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1) := by grind
    rw [hid3]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hpm2) (Int.mul_pos hpm1 hpm1))
                                   (Int.mul_pos (Int.mul_pos hrm1 hrm1) hrm1)) hpr1
  · have hquad_pos : 0 < p * (p - r) + 2 * (r - 1) := by
      have h1 : 0 < p * (p - r) := Int.mul_pos (by omega) hpr
      omega
    have hid1 :
        (r - 1) * (p - 1) * ((p * (p - 1) - (r - 1) * (p - 1)) * (p * (p - 1) - (r - 1) * (p - 1)) *
                             (p * (p - 1) - (r - 1) * (p - 1))) -
        (((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) +
          (p - 1) * (p - 1) * ((r - 1) * (r - 1) * (r - 1)) * (p - r + 1) -
          ((r - 1) * (p - 1) * ((r - 1) * (p - 1))) * ((r - 1) * (p - 1) * ((r - 1) * (p - 1)))) =
        p * (p - r) * ((p - 1) * (p - 1)) * (r - 1) * (p - r + 1) * (p * (p - r) + 2 * (r - 1)) := by grind
    rw [hid1]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hpr) (Int.mul_pos hpm1 hpm1)) hrm1) hpr1) hquad_pos

/-- Complete generic 4-orbit SA4 distribution check: all 5 Hamming-weight classes
    (`1 + 4 + 6 + 4 + 1 = 16` atoms, scaled by `D_u(p)^4`) are strictly positive and sum
    exactly to `D_u(p)^4`. -/
theorem univ_sa4_all16_atoms_pos_and_sum (p r : Int) (hp : 3 <= p) (hr1 : 2 <= r) (hr2 : r <= p - 1) :
    let D := D_u p
    let A := A_u p r
    let Q := QA_u p r
    let eps := Q - (A * A) * (A * A)
    let p4 := (A * A) * (A * A) + eps
    let p3 := (A * A * A) * (D - A) - eps
    let p2 := (A * A) * ((D - A) * (D - A)) + eps
    let p1 := A * ((D - A) * (D - A) * (D - A)) - eps
    let p0 := ((D - A) * (D - A)) * ((D - A) * (D - A)) + eps
    0 < p4 ∧ 0 < p3 ∧ 0 < p2 ∧ 0 < p1 ∧ 0 < p0 ∧
    p4 + 4 * p3 + 6 * p2 + 4 * p1 + p0 = (D * D) * (D * D) := by
  dsimp only
  have hcore := univ_sa4_atoms_pos p r hp hr1 hr2
  dsimp only at hcore
  rcases hcore with ⟨heps, hp3, hp1⟩
  have ha4_nn : 0 <= (A_u p r * A_u p r) * (A_u p r * A_u p r) := int_sq_nonneg _
  have hda2_nn : 0 <= (D_u p - A_u p r) * (D_u p - A_u p r) := int_sq_nonneg _
  have ha2_nn : 0 <= A_u p r * A_u p r := int_sq_nonneg _
  have hprod2_nn : 0 <= (A_u p r * A_u p r) * ((D_u p - A_u p r) * (D_u p - A_u p r)) :=
    Int.mul_nonneg ha2_nn hda2_nn
  have hda4_nn : 0 <= ((D_u p - A_u p r) * (D_u p - A_u p r)) *
                      ((D_u p - A_u p r) * (D_u p - A_u p r)) := int_sq_nonneg _
  refine ⟨by omega, hp3, by omega, hp1, by omega, by grind⟩

/-- **THEOREM 3 (`B1_triv` EXACT RANK-1 COLLAPSE & UNIVERSAL PSD FOR ALL `p >= 3, 2 <= r <= p - 1`)**:
    Proves `m01^2 = m00 * m11` IDENTICALLY, and therefore `∀ z0 z1 z2 : Int, 0 <= qformM3 z0 z1 z2`. -/
theorem univ_B1_triv_psd (p r : Int) (hp : 3 <= p) (hr1 : 2 <= r) (hr2 : r <= p - 1) :
    m01 p (D_u p) (A_u p r) (X3_u p r) * m01 p (D_u p) (A_u p r) (X3_u p r) =
      m00 (D_u p) (A_u p r) * m11 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r) ∧
    (∀ z0 z1 z2 : Int, 0 <= qformM3 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r) z0 z1 z2) := by
  have hdet_eq : m01 p (D_u p) (A_u p r) (X3_u p r) * m01 p (D_u p) (A_u p r) (X3_u p r) =
                 m00 (D_u p) (A_u p r) * m11 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r) := by
    simp only [m00, m01, m11, D_u, QA_u, A_u, X3_u]
    grind
  refine ⟨hdet_eq, ?_⟩
  apply M3_psd_of_top2x2 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r)
  · unfold D_u
    exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  · unfold m00 D_u A_u
    have hid : p * (p - 1) * (p * (p - 1)) * (p * (p - 1)) * ((r - 1) * (p - 1)) -
               p * (p - 1) * (p * (p - 1)) * ((r - 1) * (p - 1)) * ((r - 1) * (p - 1)) =
               p * p * (((p - 1) * (p - 1)) * ((p - 1) * (p - 1))) * (r - 1) * (p - r + 1) := by grind
    rw [hid]
    have hpm1 : 0 < p - 1 := by omega
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega))
          (Int.mul_pos (Int.mul_pos hpm1 hpm1) (Int.mul_pos hpm1 hpm1))) (by omega)) (by omega)
  · omega

/-- Explicit universal rank-1 sum-of-squares identity for `qformM3` at `(D_u, A_u, X3_u, QA_u)`:
    `(m00 * s^2) * qformM3 = (m00 * u0 + m01 * u1)^2` identically over `Int`. -/
theorem univ_B1_triv_rank1_sos (p r z0 z1 z2 : Int) :
    let D := D_u p
    let A := A_u p r
    let X3 := X3_u p r
    let QA := QA_u p r
    let s := (p - 2) * D
    let u0 := s * z0 + p * A * z2
    let u1 := s * z1 - D * z2
    (m00 D A * (s * s)) * qformM3 p D A X3 QA z0 z1 z2 =
      (m00 D A * u0 + m01 p D A X3 * u1) * (m00 D A * u0 + m01 p D A X3 * u1) := by
  dsimp only
  have hcol := M3_qform_collapse_2x2 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r) z0 z1 z2
  dsimp only at hcol
  have hdet : m01 p (D_u p) (A_u p r) (X3_u p r) * m01 p (D_u p) (A_u p r) (X3_u p r) =
              m00 (D_u p) (A_u p r) * m11 p (D_u p) (A_u p r) (X3_u p r) (QA_u p r) := by
    simp only [m00, m01, m11, D_u, QA_u, A_u, X3_u]
    grind
  grind

/-- **THEOREM 4 (`B1_0_line` EXACT ZERO ROW-SUM + `B1_chi` STRICTLY POSITIVE SPECTRUM FOR ALL `p >= 3, 2 <= r <= p - 1`)**:
    Scaling by `D4 * (p - 2) = p^4 * (p - 1)^4 * (p - 2) > 0` (so `X4_sc = (p-2) * D4 * x4c` is an exact integer):
      (1) Exact `B1_0_line` row-sum `= 0` IDENTICALLY (where `2*m = p - 1`).
      (2) Off-diagonal gap `c_diag = a^2 - 2*x3c + x4c > 0` (exact formula `(p-r)*(r-1)^2*(p-r+1) / (p^2*(p-1)*(p-2))`).
      (3) `B1_chi` 2nd eigenvalue `c_diag + (p - 2) * c_rank1 > 0` (exact formula `c_diag / (p - 1)`). -/
theorem univ_B1line_B1chi_psd (p r : Int) (hp : 3 <= p) (hr1 : 2 <= r) (hr2 : r <= p - 1) :
    let D := D_u p
    let A := A_u p r
    let X3 := X3_u p r
    let QA := QA_u p r
    -- Exact integer-scaled `X4_sc := (p - 2) * D^4 * x4c`
    let X4_sc := p * p * ((p - 1) * (p - 1) * (p - 1)) * ((r - 1) * (r - 1)) * (r - 2) * (r - 3)
    -- (1) Exact `B1_0_line` row-sum = 0 IDENTICALLY (multiplied by `2 * (p - 2)`):
    --     `2*(p-2)*(a^2 + 2*(p-2)*x3c) + ((p-3)*(p-4) + 2*(p-3))*x4c - (p-1)*p*(p-2)*qA = (p-1)*(p-2)*pp00`
    2 * (p - 2) * (D * D * A * A + 2 * (p - 2) * D * X3) +
      ((p - 3) * (p - 4) + 2 * (p - 3)) * X4_sc -
      (p - 1) * p * (p - 2) * QA =
      (p - 1) * (p - 2) * m11 p D A X3 QA ∧
    -- (2) `c_diag > 0` (scaled by `(p - 2) * D^4`):
    0 < (p - 2) * (D * D * A * A - 2 * D * X3) + X4_sc ∧
    -- (3) `B1_chi` 2nd eigenvalue `c_diag + (p - 2) * c_rank1 > 0` (scaled by `(p - 2) * D^4`):
    0 < ((p - 2) * (D * D * A * A - 2 * D * X3) + X4_sc) +
        (p - 2) * ((p - 2) * D * X3 - X4_sc - (p - 2) * (D * A * A * A - 2 * A * X3 + QA)) := by
  dsimp only
  have hrm1 : 0 < r - 1 := by omega
  have hpm1 : 0 < p - 1 := by omega
  have hpr : 0 < p - r := by omega
  have hpr1 : 0 < p - r + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [m11, D_u, QA_u, A_u, X3_u]
    grind
  · have hid_cd :
        (p - 2) * (D_u p * D_u p * A_u p r * A_u p r - 2 * D_u p * X3_u p r) +
        p * p * ((p - 1) * (p - 1) * (p - 1)) * ((r - 1) * (r - 1)) * (r - 2) * (r - 3) =
        p * p * ((p - 1) * (p - 1) * (p - 1)) * (p - r) * ((r - 1) * (r - 1)) * (p - r + 1) := by
      simp only [D_u, A_u, X3_u]
      grind
    rw [hid_cd]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega))
          (Int.mul_pos (Int.mul_pos hpm1 hpm1) hpm1)) hpr) (Int.mul_pos hrm1 hrm1)) hpr1
  · have hid_chi :
        ((p - 2) * (D_u p * D_u p * A_u p r * A_u p r - 2 * D_u p * X3_u p r) +
          p * p * ((p - 1) * (p - 1) * (p - 1)) * ((r - 1) * (r - 1)) * (r - 2) * (r - 3)) +
        (p - 2) * ((p - 2) * D_u p * X3_u p r -
          p * p * ((p - 1) * (p - 1) * (p - 1)) * ((r - 1) * (r - 1)) * (r - 2) * (r - 3) -
          (p - 2) * (D_u p * A_u p r * A_u p r * A_u p r - 2 * A_u p r * X3_u p r + QA_u p r)) =
        p * p * ((p - 1) * (p - 1)) * (p - r) * ((r - 1) * (r - 1)) * (p - r + 1) := by
      simp only [D_u, QA_u, A_u, X3_u]
      grind
    rw [hid_chi]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega))
          (Int.mul_pos hpm1 hpm1)) hpr) (Int.mul_pos hrm1 hrm1)) hpr1

/-- Exact universal `1 / (p - 1)` spectral ratio between the second `B1_chi` eigenvalue
    and `c_diag` for all integers `p, r`. -/
theorem univ_B1chi_exact_ratio (p r : Int) :
    let D := D_u p
    let A := A_u p r
    let X3 := X3_u p r
    let QA := QA_u p r
    let X4_sc := p * p * ((p - 1) * (p - 1) * (p - 1)) * ((r - 1) * (r - 1)) * (r - 2) * (r - 3)
    let c_diag_sc := (p - 2) * (D * D * A * A - 2 * D * X3) + X4_sc
    let chi_sc := c_diag_sc +
        (p - 2) * ((p - 2) * D * X3 - X4_sc - (p - 2) * (D * A * A * A - 2 * A * X3 + QA))
    (p - 1) * chi_sc = c_diag_sc := by
  dsimp only
  simp only [D_u, QA_u, A_u, X3_u]
  grind

/-! ### Part 3: Concrete Corollaries (`F_3^inf` 1/3 & 1/54, `F_5^inf` 2/5 & 7/250, `F_7^inf` 3/7 & 12/343) -/

theorem cor_F3_capset_1_3 :
    A_u 3 2 * 3 = D_u 3 ∧ QA_u 3 2 * 54 = (D_u 3 * D_u 3) * (D_u 3 * D_u 3) ∧
    (∀ z0 z1 z2 : Int, 0 <= qformM3 3 (D_u 3) (A_u 3 2) (X3_u 3 2) (QA_u 3 2) z0 z1 z2) :=
  ⟨by decide, by decide, (univ_B1_triv_psd 3 2 (by omega) (by omega) (by omega)).2⟩

theorem cor_F5_4ap_2_5 :
    A_u 5 3 * 5 = 2 * D_u 5 ∧ QA_u 5 3 * 250 = 7 * ((D_u 5 * D_u 5) * (D_u 5 * D_u 5)) ∧
    (∀ z0 z1 z2 : Int, 0 <= qformM3 5 (D_u 5) (A_u 5 3) (X3_u 5 3) (QA_u 5 3) z0 z1 z2) :=
  ⟨by decide, by decide, (univ_B1_triv_psd 5 3 (by omega) (by omega) (by omega)).2⟩

theorem cor_F7_5ap_3_7 :
    A_u 7 4 * 7 = 3 * D_u 7 ∧ QA_u 7 4 * 343 = 12 * ((D_u 7 * D_u 7) * (D_u 7 * D_u 7)) ∧
    (∀ z0 z1 z2 : Int, 0 <= qformM3 7 (D_u 7) (A_u 7 4) (X3_u 7 4) (QA_u 7 4) z0 z1 z2) :=
  ⟨by decide, by decide, (univ_B1_triv_psd 7 4 (by omega) (by omega) (by omega)).2⟩

end Erdos142.UniversalFpSOS4
