set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M023 — Universal Prime-p `B1_triv` Rank-2 Collapse & `F_7^inf` Degree-4 SOS Certificates

- **Original atlas filename:** `F7_SOS_UniversalCollapse.lean`
- **Namespace:** `Erdos142.F7SOSCollapse`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `REVISED_DEFECT_REFUTED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `B_NewTheorem`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction & defects found:**
The unedited draft extract failed Lean 4.36.0 Core compilation on `f7_4ap_sos4_exact_3_7`
with `Tactic 'decide' proved that the proposition ... is false`. Forensic audit established:

1. **All 6 original theorems prior to Part 3 (`int_sq_nonneg`, `M3_universal_nullvec`,
   `M3_qform_collapse_2x2`, `M3_psd_of_top2x2`, `f7_5ap_quartic_bracket`,
   `f7_5ap_sos4_certified_4611`) are mathematically TRUE** and are preserved verbatim
   without weakening, supplemented by the exact algebraic eliminant derivation of
   `P7_homog` (`f7_5ap_quartic_eliminant`) and the `{0, 2, 4}` line-marginal and SA4
   positivity checks (`f7_5ap_4611_marginals_and_sa4`).
2. **Defect 1 (Mathematically FALSE conjunct `(3)` in raw `f7_4ap_sos4_exact_3_7`):**
   At `D = 7, A = 3, X3 = 21, QA = 84` (`2 * 7^4 * x4b = 147`), BOTH equations asserted
   for `B1_0_line = 0` in the raw draft are mathematically FALSE:
   - Diagonal equation `2 * (D^2*A^2 + 2*D*X3 - 7*QA) + 2 * 147 = 2 * m11 7 D A X3 QA`
     evaluates to `588 = 294` (off by `+294 = +2 * 147`). The draft miscounted the four
     4-element shifts `{0, c, h, h + c}` (`h ∈ F_7`) as `2*x4a + 2*x4b` instead of the
     true `4*x4a + 0*x4b` (all 4 diagonal four-element shifts lie in the 4-AP orbit `4a`,
     with `0` shifts in orbit `4b`).
   - Off-diagonal equation `2 * (4*D*X3 - 7*QA) + 3 * 147 = 2 * m11 7 D A X3 QA`
     evaluates to `441 = 294` (off by `+147 = +1 * 147`). Despite the draft's own comment
     noting `1 shift of 4a and 2 shifts of 4b`, the Lean term erroneously wrote `+ 3 * 147`
     instead of `+ 2 * 147`.
   Both false sub-equations and the full original statement of `f7_4ap_sos4_exact_3_7`
   are formally refuted below (`defect_f7_4ap_B1_0_line_diag_refuted`,
   `defect_f7_4ap_B1_0_line_offdiag_refuted`, `defect_f7_4ap_sos4_exact_3_7_original_refuted`).
   Direct enumeration over `F_7` (`f7_line_shift_orbit_counts`) confirms the exact shift
   counts `(1, 2, 4, 0)` on the diagonal and `(0, 4, 1, 2)` off-diagonal, giving the
   honestly corrected certificate `f7_4ap_sos4_exact_3_7_corrected` where `B1_0_line`
   genuinely vanishes identically (`294 = 294` for both diagonal and off-diagonal entries).
3. **Defect 2 (Disconnected literal check in raw Part 3 conjunct `(5)`):**
   The raw draft checked only `0 < 18 ∧ 0 < 63 ∧ 4 * 63 < 18 * 18` on hardcoded integer
   literals without connecting `18` and `63` to `B1_chi` or checking `det(98 * B1_chi) = 0`.
   Here we compute `686 * B1_chi = 7 * (98 * B1_chi)` directly in the exact cyclotomic
   ring `Z[zeta_7]`, prove its exact entrywise equality with
   `3 * [[2, r1, r3], [r1, 2, r2], [r3, r2, 2]]` (`r_k = zeta_7^k + zeta_7^{-k}`),
   machine-check `tr = 18`, `e2 = 63`, `det = 0`, prove its exact `Z[zeta_7]` rank-2
   Schur-complement SOS factorization (`f7_4ap_M98chi_Z7_sos`), and prove the universal
   homogeneous integer Schur-complement PSD criterion (`M_chi_psd_of_det_nonneg`) with
   an explicit non-vacuity witness (`nonvacuity_M_chi_psd`).

**Exact formal boundary:** The representation-theoretic block-diagonalization reducing
the full `AGL(d, p)`-invariant degree-4 SOS moment matrix on `F_p^d` (`d -> ∞`) to the
explicit blocks `(B0_triv, B0_line, B1_triv, B1_0_line, B1_chi)` is external to this
Lean file. Everything within those block reductions—universal prime-`p` 3x3 -> 2x2
collapse, `F_7` orbit and line-shift counts, exact rational and `Z[zeta_7]` matrix
entries, quartic derivation and root bracket, SA4 positivity, defect refutations, and
PSD certificates—is machine-checked in standalone zero-Mathlib Lean 4.36.0 Core.
-/

namespace Erdos142.F7SOSCollapse

/-! ### Elementary Zero-Mathlib Helper -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-! ### Part 1: Universal Prime-p Rank-2 Collapse of the `B1_triv` Real 3x3 Core -/

/-- Exact integer-scaled `3 x 3` real core `M3_p` of `B1_triv` on `F_p^inf` (denominator `D`):
    representing `a = A / D`, `x3c = X3 / D^3`, `qA = QA / D^4` (so all entries are scaled by `D^4`). -/
def m00 (D A : Int) : Int := D * D * D * A - D * D * A * A
def m01 (p D A X3 : Int) : Int := 2 * D * D * A * A + (p - 2) * D * X3 - p * D * A * A * A
def m02 (D A X3 : Int) : Int := D * D * A * A - D * X3
def m11 (p D A X3 QA : Int) : Int := 4 * D * A * A * A + 4 * (p - 2) * A * X3 + (p - 2) * (p - 2) * QA - p * p * A * A * A * A
def m12 (p D A X3 QA : Int) : Int := 2 * D * A * A * A + (p - 4) * A * X3 - (p - 2) * QA
def m22 (D A X3 QA : Int) : Int := D * A * A * A - 2 * A * X3 + QA

/-- **UNIVERSAL PRIME-p NULLVECTOR THEOREM**:
    For EVERY `p, D, A, X3, QA : Int`, the vector `u = (-p * A, D, (p - 2) * D)` lies in the EXACT
    kernel of the `3 x 3` symmetric core `M3_p`. -/
theorem M3_universal_nullvec (p D A X3 QA : Int) :
    (-p * A) * m00 D A + D * m01 p D A X3 + ((p - 2) * D) * m02 D A X3 = 0 ∧
    (-p * A) * m01 p D A X3 + D * m11 p D A X3 QA + ((p - 2) * D) * m12 p D A X3 QA = 0 ∧
    (-p * A) * m02 D A X3 + D * m12 p D A X3 QA + ((p - 2) * D) * m22 D A X3 QA = 0 := by
  unfold m00 m01 m02 m11 m12 m22
  refine ⟨by grind, by grind, by grind⟩

/-- Exact quadratic form of `M3_p` on `(z0, z1, z2) ∈ Int^3`. -/
def qformM3 (p D A X3 QA z0 z1 z2 : Int) : Int :=
  m00 D A * (z0 * z0) + m11 p D A X3 QA * (z1 * z1) + m22 D A X3 QA * (z2 * z2) +
  2 * m01 p D A X3 * (z0 * z1) + 2 * m02 D A X3 * (z0 * z2) + 2 * m12 p D A X3 QA * (z1 * z2)

/-- **UNIVERSAL 3x3 -> 2x2 QUADRATIC-FORM COLLAPSE IDENTITY**:
    For EVERY `p, D, A, X3, QA, z0, z1, z2 : Int`:
      `((p - 2) * D)^2 * qformM3(z0, z1, z2) = qform2x2(u0, u1)`,
    where `u0 = (p - 2) * D * z0 + p * A * z2` and `u1 = (p - 2) * D * z1 - D * z2`. -/
theorem M3_qform_collapse_2x2 (p D A X3 QA z0 z1 z2 : Int) :
    let s := (p - 2) * D
    let u0 := s * z0 + p * A * z2
    let u1 := s * z1 - D * z2
    (s * s) * qformM3 p D A X3 QA z0 z1 z2 =
      m00 D A * (u0 * u0) + 2 * m01 p D A X3 * (u0 * u1) + m11 p D A X3 QA * (u1 * u1) := by
  dsimp only
  unfold qformM3 m00 m01 m02 m11 m12 m22
  grind

/-- **UNIVERSAL PSD CRITERION FOR `B1_triv` ON `F_p^inf`**:
    Whenever `0 < (p - 2) * D`, `0 < m00`, and `m01^2 <= m00 * m11`, the ENTIRE `3 x 3` real core `M3_p`
    is unconditionally positive semidefinite: `∀ z0 z1 z2 : Int, 0 <= qformM3 p D A X3 QA z0 z1 z2`. -/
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

/-! ### Part 2: Exact Irreducible Quartic & Certified `alpha = 4611/10000` for 5-APs in `F_7^inf` -/

/-- Exact minimal quartic `P_7(A/D) * D^4` for the `AGL(d, 7)` Degree-4 SOS 5-AP limit on `F_7^inf`. -/
def P7_homog (A D : Int) : Int :=
  14700 * (A * A * A * A) - 21420 * (A * A * A * D) +
  11626 * (A * A * D * D) - 2727 * (A * D * D * D) + 221 * (D * D * D * D)

/-- **EXACT ROOT ISOLATION FOR `F_7^inf` 5-AP DEGREE-4 SOS LIMIT**:
    `P_7(4611/10000) < 0 < P_7(4612/10000)` (certifying a sign change in `(0.4611, 0.4612)`,
    near the exact real root `0.461144041887490...`). -/
theorem f7_5ap_quartic_bracket :
    P7_homog 4611 10000 < 0 ∧ 0 < P7_homog 4612 10000 := by
  decide

/-- **EXACT ALGEBRAIC ELIMINANT DERIVATION OF `P7_homog`**:
    At the scaled `{0, 2, 4}`-line pseudo-moment with `Ds = 60*D`, `As = 60*A`,
    `x3c = (1/10)*a*(6a - 1)`, `x4c = (1/40)*a*(6a - 1)`, solving the `B1_0_line`
    zero-row-sum boundary equation uniquely yields `QAs`, and substituting `QAs`
    into the `B1_triv` `2 x 2` determinant yields `-437400000000 * A^2 * D^2 * P7_homog A D`
    identically for all `A, D : Int`. -/
theorem f7_5ap_quartic_eliminant (A D : Int) :
    let Ds  := 60 * D
    let As  := 60 * A
    let X3s := 21600 * D * A * (6 * A - D)
    let X4s := 324000 * (D * D) * A * (6 * A - D)
    let QAs := 33750 * A * (588 * (A * A * A) - 192 * (A * A * D) + 58 * (A * D * D) - 5 * (D * D * D))
    3 * m11 7 Ds As X3s QAs = Ds * Ds * As * As + 10 * Ds * X3s + 10 * X4s - 21 * QAs ∧
    m00 Ds As * m11 7 Ds As X3s QAs - m01 7 Ds As X3s * m01 7 Ds As X3s =
      -437400000000 * (A * A) * (D * D) * P7_homog A D := by
  dsimp only
  unfold m00 m01 m11 P7_homog
  refine ⟨by grind, by grind⟩

/-- **COMPLETE MACHINE-CHECKED DEGREE-4 SOS CERTIFICATE FOR 5-APs IN `F_7^inf` AT `alpha = 4611/10000`**
    (preserved verbatim from the original draft statement):
    Certifies simultaneously:
      (1) Valid line distribution `(p0, p2, p4)` on `{0, 2, 4}` (max 4 pts/line <=> 5-AP-free on `F_7`)
      (2) `B0_line >= 0` (`qA >= a^4`)
      (3) `B1_0_line >= 0` (all 3 eigenvalues `>= 0`: off-diag gap `c_diag > 0` and row-sum `>= 0`)
      (4) `B1_triv >= 0` (via `M3_psd_of_top2x2` — ALL vectors `(z0, z1, z2) ∈ Int^3`)
      (5) `B1_chi >= 0` (exact eigenvalues `c_diag > 0` (x2) and `c_diag + 5 * c_rank1 > 0` (x1)). -/
theorem f7_5ap_sos4_certified_4611 :
    let D  : Int := 10000
    let A  : Int := 4611
    let X3 : Int := 1000 * A * (6 * A - D)
    let X4 : Int := 2500000 * A * (6 * A - D)
    let QA : Int := 463106 * 1000000000
    (0 <= 8 * D * D - 7 * A * (5 * D - 6 * A) ∧
     0 <= 14 * A * (3 * D - 6 * A) ∧
     0 <= 7 * A * (6 * A - D)) ∧
    A * A * A * A <= QA ∧
    (0 < D * D * A * A - 2 * D * X3 + X4 ∧
     3 * m11 7 D A X3 QA <= D * D * A * A + 10 * D * X3 + 10 * X4 - 21 * QA) ∧
    (∀ z0 z1 z2 : Int, 0 <= qformM3 7 D A X3 QA z0 z1 z2) ∧
    (0 < D * D * A * A - 2 * D * X3 + X4 ∧
     0 < (D * D * A * A - 2 * D * X3 + X4) + 5 * (D * X3 - X4 - (D * A * A * A - 2 * A * X3 + QA))) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  exact M3_psd_of_top2x2 7 10000 4611 (1000 * 4611 * (6 * 4611 - 10000)) (463106 * 1000000000)
    (by decide) (by decide) (by decide)

/-- Supplementary verification for the `alpha = 4611/10000` 5-AP witness:
    (1) Exact normalization and collinear marginals 1, 2, 3, 4 of `(p0, p2, p4)`;
    (2) Strict positivity of the coplanar 4-orbit SA4 atomic probabilities
        (`eps = qA - a^4 > 0`, `atom3 = a^3*(1-a) - eps > 0`, `atom1 = a*(1-a)^3 - eps > 0`). -/
theorem f7_5ap_4611_marginals_and_sa4 :
    let D  : Int := 10000
    let A  : Int := 4611
    let X3 : Int := 1000 * A * (6 * A - D)
    let X4 : Int := 2500000 * A * (6 * A - D)
    let QA : Int := 463106 * 1000000000
    let P0 : Int := 8 * D * D - 7 * A * (5 * D - 6 * A)
    let P2 : Int := 14 * A * (3 * D - 6 * A)
    let P4 : Int := 7 * A * (6 * A - D)
    let eps : Int := QA - A * A * A * A
    (P0 + P2 + P4 = 8 * D * D ∧
     2 * P2 + 4 * P4 = 7 * (8 * D * A) ∧
     1 * P2 + 6 * P4 = 21 * (8 * A * A) ∧
     4 * P4 * D * D = 35 * 8 * D * X3 ∧
     1 * P4 * D * D = 35 * 8 * X4) ∧
    (0 < eps ∧
     0 < A * A * A * (D - A) - eps ∧
     0 < A * (D - A) * (D - A) * (D - A) - eps) := by
  decide

/-! ### Part 3: Forensic Refutation of Defective Raw `f7_4ap_sos4_exact_3_7` & Honest Exact Correction -/

/-! #### 3.1 Exact Finite Enumeration of `F_7` Subsets, Orbits, Marginals, and Line Shifts -/

/-- Test membership of `i ∈ {0..6}` in a 7-bit subset mask `m : Nat`. -/
def inMask7 (m i : Nat) : Bool :=
  (m >>> (i % 7)) % 2 == 1

/-- Subset cardinality `|m|` for a 7-bit mask `m ⊆ F_7`. -/
def popcount7 (m : Nat) : Nat :=
  (if inMask7 m 0 then 1 else 0) + (if inMask7 m 1 then 1 else 0) +
  (if inMask7 m 2 then 1 else 0) + (if inMask7 m 3 then 1 else 0) +
  (if inMask7 m 4 then 1 else 0) + (if inMask7 m 5 then 1 else 0) +
  (if inMask7 m 6 then 1 else 0)

/-- Universal quantifier over `0 <= i < n` returning `Bool`. -/
def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allNat k p && p k

/-- Existential quantifier over `0 <= i < n` returning `Bool`. -/
def anyNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => anyNat k p || p k

/-- Exact natural count of indices `0 <= i < n` satisfying `p i = true`. -/
def countNat (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countNat k p + (if p k then 1 else 0)

/-- Exact binary-tree universal check over `base * 2^k <= m < (base + 1) * 2^k` (recursion depth `k`). -/
def allPow2 (k : Nat) (base : Nat) (p : Nat → Bool) : Bool :=
  match k with
  | 0 => p base
  | k' + 1 => allPow2 k' (base * 2) p && allPow2 k' (base * 2 + 1) p

/-- Exact binary-tree count over `base * 2^k <= m < (base + 1) * 2^k` (recursion depth `k`). -/
def countPow2 (k : Nat) (base : Nat) (p : Nat → Bool) : Nat :=
  match k with
  | 0 => if p base then 1 else 0
  | k' + 1 => countPow2 k' (base * 2) p + countPow2 k' (base * 2 + 1) p

/-- Exact binary-tree integer sum over `base * 2^k <= m < (base + 1) * 2^k` (recursion depth `k`). -/
def sumPow2Int (k : Nat) (base : Nat) (f : Nat → Int) : Int :=
  match k with
  | 0 => f base
  | k' + 1 => sumPow2Int k' (base * 2) f + sumPow2Int k' (base * 2 + 1) f

/-- Soundness of `allPow2`: if `allPow2 k base p = true`, then `p m = true` for every
    `m` in `[base * 2^k, (base + 1) * 2^k)`. -/
theorem allPow2_sound (p : Nat → Bool) :
    ∀ k base m, allPow2 k base p = true →
      base * (2 ^ k) <= m → m < (base + 1) * (2 ^ k) → p m = true
  | 0, base, m, h, hlo, hhi => by
    have hpow : (2 : Nat) ^ 0 = 1 := rfl
    rw [hpow] at hlo hhi
    have hm : m = base := by omega
    subst hm
    exact h
  | k' + 1, base, m, h, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : (2 : Nat) ^ (k' + 1) = 2 * (2 ^ k') := by
      rw [Nat.pow_succ]
      omega
    rw [hpow] at hlo hhi
    by_cases hlt : m < (base * 2 + 1) * (2 ^ k')
    · exact allPow2_sound p k' (base * 2) m h.1 (by grind) hlt
    · exact allPow2_sound p k' (base * 2 + 1) m h.2 (by omega) (by grind)

/-- Does 7-bit mask `m ⊆ F_7` contain a non-trivial `k`-term arithmetic progression? -/
def hasKAP7 (k m : Nat) : Bool :=
  anyNat 7 fun x =>
    anyNat 6 fun d0 =>
      let d := d0 + 1
      allNat k fun j => inMask7 m ((x + j * d) % 7)

/-- 7-bit mask of the line-shift subset `{0, c1, h, h + c2} ⊆ F_7`. -/
def shiftMask7 (c1 c2 h : Nat) : Nat :=
  (1 <<< 0) ||| (1 <<< (c1 % 7)) ||| (1 <<< (h % 7)) ||| (1 <<< ((h + c2) % 7))

/-- **EXACT `F_7` ORBIT & AP-FREENESS ENUMERATION**:
    Directly over all `2^7 = 128` subsets of `F_7`:
      (1) A subset of `F_7` is 5-AP-free iff its cardinality is `<= 4` (justifying Part 2);
      (2) Among the 35 subsets of size 3: 21 have a 3-AP (`3a`), 14 are 3-AP-free (`3b`), and 0 have a 4-AP;
      (3) Among the 35 subsets of size 4: 21 contain a 4-AP (`4a`), and 14 are 4-AP-free (`4b`). -/
theorem f7_orbit_counts_and_4ap_free :
    (∀ m : Nat, m < 128 → (!(hasKAP7 5 m)) = decide (popcount7 m <= 4)) ∧
    countPow2 7 0 (fun m => popcount7 m == 3 && hasKAP7 3 m) = 21 ∧
    countPow2 7 0 (fun m => popcount7 m == 3 && !(hasKAP7 3 m)) = 14 ∧
    countPow2 7 0 (fun m => popcount7 m == 3 && hasKAP7 4 m) = 0 ∧
    countPow2 7 0 (fun m => popcount7 m == 4 && hasKAP7 4 m) = 21 ∧
    countPow2 7 0 (fun m => popcount7 m == 4 && !(hasKAP7 4 m)) = 14 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro m hm
  have hall : allPow2 7 0 (fun x => (!(hasKAP7 5 x)) == decide (popcount7 x <= 4)) = true := by
    decide
  have h1 := allPow2_sound (fun x => (!(hasKAP7 5 x)) == decide (popcount7 x <= 4)) 7 0 m hall
    (by omega) (by exact hm)
  exact beq_iff_eq.mp h1

/-- Scaled probability weight (multiplied by `98`) of subset `m ⊆ F_7` under `(p0, p3b, p4b) = (1/7, 3/7, 3/7)`:
    `14` on `∅`, `3` on each of the 14 subsets in `3b`, and `3` on each of the 14 subsets in `4b`. -/
def weight98_4ap (m : Nat) : Int :=
  if m == 0 then 14
  else if popcount7 m == 3 && !(hasKAP7 3 m) then 3
  else if popcount7 m == 4 && !(hasKAP7 4 m) then 3
  else 0

/-- Scaled moment `98 * Pr[T ⊆ A ∩ L]` for a subset mask `T ⊆ F_7`. -/
def moment98_4ap (t : Nat) : Int :=
  sumPow2Int 7 0 fun m => if (m &&& t) == t then weight98_4ap m else 0

/-- **EXACT SUBSET MOMENTS OF `(p0, p3b, p4b) = (1/7, 3/7, 3/7)` ON `F_7`**:
    Machine-checks over EVERY subset `T ⊆ F_7` of cardinality `1, 2, 3, 4` that:
      - Total weight is `98` (`14 + 14*3 + 14*3 = 98`), and every supported subset is 4-AP-free;
      - Every 1-subset has moment `42/98 = 3/7 = a`;
      - Every 2-subset has moment `18/98 = 9/49 = a^2`;
      - Every 3-subset (BOTH orbits `3a` and `3b`) has moment `6/98 = 3/49 = x3`;
      - Every 4-subset in orbit `4a` (4-AP) has moment `0` (`x4a = 0`);
      - Every 4-subset in orbit `4b` (4-AP-free) has moment `3/98 = x4b`. -/
theorem f7_4ap_3_7_exact_subset_moments :
    sumPow2Int 7 0 weight98_4ap = 98 ∧
    (∀ m : Nat, m < 128 → weight98_4ap m ≠ 0 → hasKAP7 4 m = false) ∧
    (∀ t : Nat, t < 128 →
      (popcount7 t = 1 → moment98_4ap t = 42) ∧
      (popcount7 t = 2 → moment98_4ap t = 18) ∧
      (popcount7 t = 3 → moment98_4ap t = 6) ∧
      (popcount7 t = 4 → hasKAP7 4 t = true → moment98_4ap t = 0) ∧
      (popcount7 t = 4 → hasKAP7 4 t = false → moment98_4ap t = 3)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm hne
    have hall : allPow2 7 0 (fun x => if weight98_4ap x == 0 then true else !(hasKAP7 4 x)) = true := by
      decide
    have h1 := allPow2_sound (fun x => if weight98_4ap x == 0 then true else !(hasKAP7 4 x)) 7 0 m hall
      (by omega) (by exact hm)
    have hbeq : (weight98_4ap m == 0) = false := by
      cases hq : (weight98_4ap m == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp hq) hne
    rw [hbeq] at h1
    cases h4 : hasKAP7 4 m
    · rfl
    · simp [h4] at h1
  · intro t ht
    have hall : allPow2 7 0 (fun x =>
        if popcount7 x == 1 then moment98_4ap x == 42
        else if popcount7 x == 2 then moment98_4ap x == 18
        else if popcount7 x == 3 then moment98_4ap x == 6
        else if popcount7 x == 4 then
          if hasKAP7 4 x then moment98_4ap x == 0 else moment98_4ap x == 3
        else true) = true := by
      decide
    have h1 := allPow2_sound _ 7 0 t hall (by omega) (by exact ht)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hpc; simp [hpc] at h1; exact h1
    · intro hpc; simp [hpc] at h1; exact h1
    · intro hpc; simp [hpc] at h1; exact h1
    · intro hpc h4; simp [hpc, h4] at h1; exact h1
    · intro hpc h4; simp [hpc, h4] at h1; exact h1

/-- Count how many shifts `h ∈ {0..6}` produce a shift subset `shiftMask7 c1 c2 h`
    of `(size2, size3, orb4a, orb4b)`. -/
def shiftOrbitCounts (c1 c2 : Nat) : Nat × Nat × Nat × Nat :=
  (countNat 7 (fun h => popcount7 (shiftMask7 c1 c2 h) == 2),
   countNat 7 (fun h => popcount7 (shiftMask7 c1 c2 h) == 3),
   countNat 7 (fun h => popcount7 (shiftMask7 c1 c2 h) == 4 && hasKAP7 4 (shiftMask7 c1 c2 h)),
   countNat 7 (fun h => popcount7 (shiftMask7 c1 c2 h) == 4 && !(hasKAP7 4 (shiftMask7 c1 c2 h))))

/-- **EXACT `B1_0_line` SHIFT-ORBIT ENUMERATION ON `F_7`**:
    Directly verifies over all `c1, c2 ∈ {1, 2, 3}` that:
      - Every diagonal entry (`c1 = c2`) has counts `(1, 2, 4, 0)` -> `a^2 + 2*x3 + 4*x4a + 0*x4b`
        (explaining why the raw draft's `+ 2 * 147` on `x4b` was wrong);
      - Every off-diagonal entry (`c1 ≠ c2`) has counts `(0, 4, 1, 2)` -> `4*x3 + 1*x4a + 2*x4b`
        (explaining why the raw draft's `+ 3 * 147` on `x4b` was wrong). -/
theorem f7_line_shift_orbit_counts :
    shiftOrbitCounts 1 1 = (1, 2, 4, 0) ∧
    shiftOrbitCounts 2 2 = (1, 2, 4, 0) ∧
    shiftOrbitCounts 3 3 = (1, 2, 4, 0) ∧
    shiftOrbitCounts 1 2 = (0, 4, 1, 2) ∧
    shiftOrbitCounts 1 3 = (0, 4, 1, 2) ∧
    shiftOrbitCounts 2 1 = (0, 4, 1, 2) ∧
    shiftOrbitCounts 2 3 = (0, 4, 1, 2) ∧
    shiftOrbitCounts 3 1 = (0, 4, 1, 2) ∧
    shiftOrbitCounts 3 2 = (0, 4, 1, 2) := by
  decide

/-! #### 3.2 Formal Refutation of the Original Defective Statements in `f7_4ap_sos4_exact_3_7` -/

/-- **DEFECT REFUTATION (3a — DIAGONAL `B1_0_line` EQUATION)**:
    The raw draft asserted `2 * (D^2*A^2 + 2*D*X3 - 7*QA) + 2 * 147 = 2 * m11 7 D A X3 QA`
    at `(D, A, X3, QA) = (7, 3, 21, 84)`. In fact LHS = `588` while RHS = `294`, so the
    equality is FALSE (off by `+294 = +2 * 147` from miscounting `4*x4a + 0*x4b` as `2*x4a + 2*x4b`). -/
theorem defect_f7_4ap_B1_0_line_diag_refuted :
    let D  : Int := 7
    let A  : Int := 3
    let X3 : Int := 21
    let QA : Int := 84
    2 * (D * D * A * A + 2 * D * X3 - 7 * QA) + 2 * 147 = 588 ∧
    2 * m11 7 D A X3 QA = 294 ∧
    ¬ (2 * (D * D * A * A + 2 * D * X3 - 7 * QA) + 2 * 147 = 2 * m11 7 D A X3 QA) := by
  decide

/-- **DEFECT REFUTATION (3b — OFF-DIAGONAL `B1_0_line` EQUATION)**:
    The raw draft asserted `2 * (4*D*X3 - 7*QA) + 3 * 147 = 2 * m11 7 D A X3 QA`
    at `(D, A, X3, QA) = (7, 3, 21, 84)`. In fact LHS = `441` while RHS = `294`, so the
    equality is FALSE (off by `+147 = +1 * 147` from writing `+ 3 * 147` instead of `+ 2 * 147`). -/
theorem defect_f7_4ap_B1_0_line_offdiag_refuted :
    let D  : Int := 7
    let A  : Int := 3
    let X3 : Int := 21
    let QA : Int := 84
    2 * (4 * D * X3 - 7 * QA) + 3 * 147 = 441 ∧
    2 * m11 7 D A X3 QA = 294 ∧
    ¬ (2 * (4 * D * X3 - 7 * QA) + 3 * 147 = 2 * m11 7 D A X3 QA) := by
  decide

/-- **FORMAL REFUTATION OF THE FULL ORIGINAL `f7_4ap_sos4_exact_3_7` PROPOSITION**:
    The exact conjunction stated in the raw draft is mathematically FALSE because
    conjunct `(3)` fails on BOTH its diagonal (`588 ≠ 294`) and off-diagonal (`441 ≠ 294`) equations. -/
theorem defect_f7_4ap_sos4_exact_3_7_original_refuted :
    ¬ (let D  : Int := 7
       let A  : Int := 3
       let X3 : Int := 21
       let QA : Int := 84
       (1 + 3 + 3 = 7 ∧ 3 * 3 + 4 * 3 = 21 ∧ 3 * 3 + 6 * 3 = 27) ∧
       A * A * A * A < QA ∧
       (2 * (D * D * A * A + 2 * D * X3 - 7 * QA) + 2 * 147 = 2 * m11 7 D A X3 QA ∧
        2 * (4 * D * X3 - 7 * QA) + 3 * 147 = 2 * m11 7 D A X3 QA) ∧
       (∀ z0 z1 z2 : Int, 0 <= qformM3 7 D A X3 QA z0 z1 z2) ∧
       (0 < (18 : Int) ∧ 0 < (63 : Int) ∧ 4 * (63 : Int) < 18 * 18)) := by
  intro h
  exact defect_f7_4ap_B1_0_line_diag_refuted.2.2 h.2.2.1.1

/-! #### 3.3 Exact Cyclotomic `Z[zeta_7]` Computation of `B1_chi` & Universal Schur-Complement SOS -/

/-- Exact element of the cyclotomic ring `Z[zeta_7] = Z[w] / (1 + w + w^2 + w^3 + w^4 + w^5 + w^6)`
    represented in the integral basis `(1, w, w^2, w^3, w^4, w^5)`. -/
structure Z7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  deriving DecidableEq

def z7Zero : Z7 := ⟨0, 0, 0, 0, 0, 0⟩
def z7OfInt (n : Int) : Z7 := ⟨n, 0, 0, 0, 0, 0⟩

def z7Add (u v : Z7) : Z7 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4, u.c5 + v.c5⟩

def z7Sub (u v : Z7) : Z7 :=
  ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3, u.c4 - v.c4, u.c5 - v.c5⟩

def z7Scale (s : Int) (u : Z7) : Z7 :=
  ⟨s * u.c0, s * u.c1, s * u.c2, s * u.c3, s * u.c4, s * u.c5⟩

/-- Exact reduced power `zeta_7^(k mod 7)` in `Z[zeta_7]`. -/
def z7Pow (k : Nat) : Z7 :=
  match k % 7 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1⟩

/-- Multiply an element of `Z[zeta_7]` by `zeta_7` (using `w^6 = -1 - w - w^2 - w^3 - w^4 - w^5`). -/
def z7MulW (u : Z7) : Z7 :=
  ⟨-u.c5, u.c0 - u.c5, u.c1 - u.c5, u.c2 - u.c5, u.c3 - u.c5, u.c4 - u.c5⟩

/-- Exact ring multiplication in `Z[zeta_7]`. -/
def z7Mul (u v : Z7) : Z7 :=
  let v1 := z7MulW v
  let v2 := z7MulW v1
  let v3 := z7MulW v2
  let v4 := z7MulW v3
  let v5 := z7MulW v4
  z7Add (z7Scale u.c0 v)
    (z7Add (z7Scale u.c1 v1)
      (z7Add (z7Scale u.c2 v2)
        (z7Add (z7Scale u.c3 v3)
          (z7Add (z7Scale u.c4 v4) (z7Scale u.c5 v5)))))

def sumNatZ7 (n : Nat) (f : Nat → Z7) : Z7 :=
  match n with
  | 0 => z7Zero
  | k + 1 => z7Add (sumNatZ7 k f) (f k)

/-- Real cyclotomic periods `r_k = zeta_7^k + zeta_7^{-k} = 2 cos(2πk/7)` in `Z[zeta_7]`. -/
def r1Z7 : Z7 := z7Add (z7Pow 1) (z7Pow 6)
def r2Z7 : Z7 := z7Add (z7Pow 2) (z7Pow 5)
def r3Z7 : Z7 := z7Add (z7Pow 3) (z7Pow 4)

/-- Scaled `686 = 7 * 98` same-line moment value for a shift subset `m ⊆ F_7` at `alpha = 3/7`:
    `686 * (9/49) = 126`, `686 * (3/49) = 42`, `686 * 0 = 0`, `686 * (3/98) = 21`. -/
def moment686_same (m : Nat) : Int :=
  match popcount7 m with
  | 2 => 126
  | 3 => 42
  | 4 => if hasKAP7 4 m then 0 else 21
  | _ => 0

/-- Check whether 3 points `(x1, y1), (x2, y2), (x3, y3) ∈ F_7^2` are collinear. -/
def col3F7 (x1 y1 x2 y2 x3 y3 : Nat) : Bool :=
  let dx1 : Int := (x2 : Int) - (x1 : Int)
  let dy1 : Int := (y2 : Int) - (y1 : Int)
  let dx2 : Int := (x3 : Int) - (x1 : Int)
  let dy2 : Int := (y3 : Int) - (y1 : Int)
  (dx1 * dy2 - dy1 * dx2) % 7 == 0

/-- Scaled `686 = 7 * 98` different-line moment value for `{(0,0), (c1,0), (s,t), (s, t+c2)} ⊆ F_7^2`
    at `alpha = 3/7`: `686 * a^3 = 54`, `686 * (a*x3) = 18`, `686 * qA = 24`. -/
def moment686_diff (c1 s t c2 : Nat) : Int :=
  let c1m := c1 % 7
  let sm := s % 7
  let tm := t % 7
  let t2m := (t + c2) % 7
  let p3 := (sm == 0 && (tm == 0 || t2m == 0)) || (sm == c1m && (tm == 0 || t2m == 0))
  if p3 then 54
  else
    let anyCol :=
      col3F7 0 0 c1m 0 sm tm ||
      col3F7 0 0 c1m 0 sm t2m ||
      col3F7 0 0 sm tm sm t2m ||
      col3F7 c1m 0 sm tm sm t2m
    if anyCol then 18 else 24

/-- Exact `686 * B1_chi(c1, c2)` in `Z[zeta_7]` computed directly from the `F_7` same-line sum
    minus the `F_7^2` different-line sum with phase `zeta_7^(4*(c1 - c2))`. -/
def B1chi686 (c1 c2 : Nat) : Z7 :=
  let phase := (4 * (c1 + 7 - c2 % 7)) % 7
  let sameSum := sumNatZ7 7 fun h =>
    z7Scale (moment686_same (shiftMask7 c1 c2 h)) (z7Pow ((phase + 7 - h) % 7))
  let diffSum := sumNatZ7 7 fun s =>
    sumNatZ7 7 fun t =>
      z7Scale (moment686_diff c1 s t c2) (z7Pow ((phase + 14 - s - t) % 7))
  z7Sub sameSum diffSum

/-- The closed-form `3 x 3` real cyclotomic matrix `M98 = 3 * [[2, r1, r3], [r1, 2, r2], [r3, r2, 2]]`. -/
def M98chi (i j : Nat) : Z7 :=
  match i, j with
  | 1, 1 => z7OfInt 6
  | 2, 2 => z7OfInt 6
  | 3, 3 => z7OfInt 6
  | 1, 2 => z7Scale 3 r1Z7
  | 2, 1 => z7Scale 3 r1Z7
  | 1, 3 => z7Scale 3 r3Z7
  | 3, 1 => z7Scale 3 r3Z7
  | 2, 3 => z7Scale 3 r2Z7
  | 3, 2 => z7Scale 3 r2Z7
  | _, _ => z7Zero

/-- Exact trace, sum of `2 x 2` principal minors (`e2`), and determinant of a `3 x 3` matrix over `Z[zeta_7]`. -/
def z7Trace3 (M : Nat → Nat → Z7) : Z7 :=
  z7Add (z7Add (M 1 1) (M 2 2)) (M 3 3)

def z7E2_3 (M : Nat → Nat → Z7) : Z7 :=
  let d12 := z7Sub (z7Mul (M 1 1) (M 2 2)) (z7Mul (M 1 2) (M 2 1))
  let d13 := z7Sub (z7Mul (M 1 1) (M 3 3)) (z7Mul (M 1 3) (M 3 1))
  let d23 := z7Sub (z7Mul (M 2 2) (M 3 3)) (z7Mul (M 2 3) (M 3 2))
  z7Add (z7Add d12 d13) d23

def z7Det3 (M : Nat → Nat → Z7) : Z7 :=
  let c1 := z7Mul (M 1 1) (z7Sub (z7Mul (M 2 2) (M 3 3)) (z7Mul (M 2 3) (M 3 2)))
  let c2 := z7Mul (M 1 2) (z7Sub (z7Mul (M 2 1) (M 3 3)) (z7Mul (M 2 3) (M 3 1)))
  let c3 := z7Mul (M 1 3) (z7Sub (z7Mul (M 2 1) (M 3 2)) (z7Mul (M 2 2) (M 3 1)))
  z7Add (z7Sub c1 c2) c3

/-- **EXACT `Z[zeta_7]` VERIFICATION OF `98 * B1_chi` AND ITS CHARACTERISTIC POLYNOMIAL**:
    Proves directly in the cyclotomic ring `Z[zeta_7]` that:
      (1) All 9 entries of `686 * B1_chi` equal `7 * M98chi` (so `98 * B1_chi = 3 * [[2, r1, r3], [r1, 2, r2], [r3, r2, 2]]`);
      (2) The exact characteristic polynomial of `98 * B1_chi` is `t * (t^2 - 18*t + 63)`
          (`tr = 18`, `e2 = 63`, `det = 0`, zero cyclotomic remainder);
      (3) The periods `r1, r2, r3` satisfy `r1 + r2 + r3 = -1`, `r1*r2 + r2*r3 + r3*r1 = -2`,
          `r1*r2*r3 = 1`, and `r1^2 + r2^2 + r3^2 = 5`. -/
theorem f7_4ap_B1_chi_exact_Z7 :
    (allNat 3 (fun i0 => allNat 3 (fun j0 =>
      B1chi686 (i0 + 1) (j0 + 1) == z7Scale 7 (M98chi (i0 + 1) (j0 + 1)))) = true) ∧
    (z7Trace3 M98chi = z7OfInt 18 ∧
     z7E2_3 M98chi = z7OfInt 63 ∧
     z7Det3 M98chi = z7OfInt 0) ∧
    (z7Add (z7Add r1Z7 r2Z7) r3Z7 = z7OfInt (-1) ∧
     z7Add (z7Add (z7Mul r1Z7 r2Z7) (z7Mul r2Z7 r3Z7)) (z7Mul r3Z7 r1Z7) = z7OfInt (-2) ∧
     z7Mul (z7Mul r1Z7 r2Z7) r3Z7 = z7OfInt 1 ∧
     z7Add (z7Add (z7Mul r1Z7 r1Z7) (z7Mul r2Z7 r2Z7)) (z7Mul r3Z7 r3Z7) = z7OfInt 5) := by
  decide

/-- Exact quadratic form of `M98chi = 3 * [[2, r1, r3], [r1, 2, r2], [r3, r2, 2]]` in `Z[zeta_7]`
    evaluated on integer vectors `(x, y, z) ∈ Int^3`. -/
def qformM98chi (x y z : Int) : Z7 :=
  let diag := z7Scale (6 * (x * x + y * y + z * z)) (z7OfInt 1)
  let t12 := z7Scale (6 * x * y) r1Z7
  let t13 := z7Scale (6 * x * z) r3Z7
  let t23 := z7Scale (6 * y * z) r2Z7
  z7Add diag (z7Add t12 (z7Add t13 t23))

/-- **EXACT RANK-2 `Z[zeta_7]` SCHUR-COMPLEMENT SOS FACTORIZATION OF `98 * B1_chi`**:
    Unconditionally for EVERY `(x, y, z) ∈ Int^3`, in the exact cyclotomic ring `Z[zeta_7]`:
      `2 * (4 - r1^2) * qformM98chi(x, y, z) = 3 * ((4 - r1^2) * L1^2 + L2^2)`,
    where `L1 = 2*x + r1*y + r3*z` and `L2 = (4 - r1^2)*y + (2*r2 - r1*r3)*z` in `Z[zeta_7]`,
    with `4 - r1^2 = 2 - r2 > 0` (`2 - 2 cos(4π/7) ≈ 2.445 > 0`). -/
theorem f7_4ap_M98chi_Z7_sos (x y z : Int) :
    let d := z7Sub (z7OfInt 4) (z7Mul r1Z7 r1Z7)
    let L1 := z7Add (z7OfInt (2 * x)) (z7Add (z7Scale y r1Z7) (z7Scale z r3Z7))
    let L2 := z7Add (z7Scale y d) (z7Scale z (z7Sub (z7Scale 2 r2Z7) (z7Mul r1Z7 r3Z7)))
    d = z7Sub (z7OfInt 2) r2Z7 ∧
    z7Mul (z7Scale 2 d) (qformM98chi x y z) =
      z7Scale 3 (z7Add (z7Mul d (z7Mul L1 L1)) (z7Mul L2 L2)) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  unfold qformM98chi r1Z7 r2Z7 r3Z7 z7Mul z7MulW z7Add z7Sub z7Scale z7OfInt z7Pow
  simp only [Z7.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **UNCONDITIONAL HOMOGENEOUS SCHUR-COMPLEMENT IDENTITY FOR `M_chi`**:
    For ALL integers `S, R1, R2, R3, x, y, z : Int`, letting
    `q = 2*S*(x^2 + y^2 + z^2) + 2*(R1*x*y + R3*x*z + R2*y*z)`:
      `2*S*(4*S^2 - R1^2)*q = (4*S^2 - R1^2)*(2*S*x + R1*y + R3*z)^2 + ((4*S^2 - R1^2)*y + (2*S*R2 - R1*R3)*z)^2 + 4*S*z^2*(4*S^3 + R1*R2*R3 - (R1^2 + R2^2 + R3^2)*S)`.
    When `(R1, R2, R3) = S*(2 cos 2π/7, 2 cos 4π/7, 2 cos 6π/7)`, the final determinant term
    vanishes identically (`4 + 1 - 5 = 0`), collapsing to a rank-2 sum of two squares. -/
theorem M_chi_schur_sos_identity (S R1 R2 R3 x y z : Int) :
    let q := 2 * S * (x * x + y * y + z * z) + 2 * (R1 * x * y + R3 * x * z + R2 * y * z)
    2 * S * (4 * S * S - R1 * R1) * q =
      (4 * S * S - R1 * R1) * ((2 * S * x + R1 * y + R3 * z) * (2 * S * x + R1 * y + R3 * z)) +
      ((4 * S * S - R1 * R1) * y + (2 * S * R2 - R1 * R3) * z) *
      ((4 * S * S - R1 * R1) * y + (2 * S * R2 - R1 * R3) * z) +
      4 * S * (z * z) * (4 * S * S * S + R1 * R2 * R3 - (R1 * R1 + R2 * R2 + R3 * R3) * S) := by
  dsimp only
  grind

/-- **UNCONDITIONAL PSD CRITERION FOR `M_chi`**:
    Whenever `0 < S`, `R1^2 < 4 * S^2`, and `(R1^2 + R2^2 + R3^2) * S <= 4 * S^3 + R1 * R2 * R3`
    (nonnegative determinant), `q(x, y, z) >= 0` for ALL `(x, y, z) ∈ Int^3`. -/
theorem M_chi_psd_of_det_nonneg (S R1 R2 R3 : Int)
    (hS : 0 < S)
    (hR1 : R1 * R1 < 4 * S * S)
    (hdet : (R1 * R1 + R2 * R2 + R3 * R3) * S <= 4 * S * S * S + R1 * R2 * R3) :
    ∀ x y z : Int,
      0 <= 2 * S * (x * x + y * y + z * z) + 2 * (R1 * x * y + R3 * x * z + R2 * y * z) := by
  intro x y z
  let q := 2 * S * (x * x + y * y + z * z) + 2 * (R1 * x * y + R3 * x * z + R2 * y * z)
  have hid := M_chi_schur_sos_identity S R1 R2 R3 x y z
  dsimp only at hid
  have hgap : 0 < 4 * S * S - R1 * R1 := by omega
  have hnn1 :
      0 <= (4 * S * S - R1 * R1) * ((2 * S * x + R1 * y + R3 * z) * (2 * S * x + R1 * y + R3 * z)) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hnn2 :
      0 <= ((4 * S * S - R1 * R1) * y + (2 * S * R2 - R1 * R3) * z) *
           ((4 * S * S - R1 * R1) * y + (2 * S * R2 - R1 * R3) * z) :=
    int_sq_nonneg _
  have hnn3 :
      0 <= 4 * S * (z * z) * (4 * S * S * S + R1 * R2 * R3 - (R1 * R1 + R2 * R2 + R3 * R3) * S) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg z)) (by omega)
  have hprod_nn : 0 <= (2 * S * (4 * S * S - R1 * R1)) * q := by
    change 0 <= 2 * S * (4 * S * S - R1 * R1) * q
    rw [hid]
    omega
  have hfac_pos : 0 < 2 * S * (4 * S * S - R1 * R1) :=
    Int.mul_pos (by omega) hgap
  by_cases hge : 0 <= q
  · exact hge
  · exfalso
    have hlt : q < 0 := by omega
    have hm := Int.mul_neg_of_pos_of_neg hfac_pos hlt
    omega

/-- **NON-VACUITY OF `M_chi_psd_of_det_nonneg`**:
    Explicit integer witness `(S, R1, R2, R3) = (10000, 12470, -4450, -18019)`
    (the 4-decimal rounding of `(2 cos 2π/7, 2 cos 4π/7, 2 cos 6π/7)`) satisfies all three
    hypotheses of `M_chi_psd_of_det_nonneg` and certifies global PSD-ness over `Int^3`. -/
theorem nonvacuity_M_chi_psd :
    let S : Int := 10000
    let R1 : Int := 12470
    let R2 : Int := -4450
    let R3 : Int := -18019
    0 < S ∧
    R1 * R1 < 4 * S * S ∧
    (R1 * R1 + R2 * R2 + R3 * R3) * S <= 4 * S * S * S + R1 * R2 * R3 ∧
    (∀ x y z : Int,
      0 <= 2 * S * (x * x + y * y + z * z) + 2 * (R1 * x * y + R3 * x * z + R2 * y * z)) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact M_chi_psd_of_det_nonneg 10000 12470 (-4450) (-18019) (by decide) (by decide) (by decide)

/-! #### 3.4 Honestly Corrected Rational Degree-4 SOS Certificate for 4-APs in `F_7^inf` at `alpha = 3/7` -/

/-- **HONESTLY CORRECTED EXACT RATIONAL DEGREE-4 SOS CERTIFICATE FOR 4-APs IN `F_7^inf` AT `alpha = 3/7`**:
    Replaces the two false `B1_0_line` equations of the raw draft with the exact shift-verified
    identities `(1, 2, 4, 0)` (diagonal, coefficient `0` on `x4b`) and `(0, 4, 1, 2)`
    (off-diagonal, coefficient `2` on `x4b`), and strengthens conjuncts `(2)`, `(4)`, `(5)` with
    coplanar SA4 atom positivity, exact rank-1 `B1_triv` determinant equality, and exact
    `Z[zeta_7]` verification of `charpoly(98 * B1_chi) = t * (t^2 - 18*t + 63)`:
      (1) Line probability distribution `(p0, p3b, p4b) = (1/7, 3/7, 3/7)` marginals (`a = 3/7`, `x2 = 9/49`,
          and via `f7_4ap_3_7_exact_subset_moments`: `x3a = x3b = 3/49`, `x4a = 0`, `x4b = 3/98`);
      (2) `B0_line >= 0` (`qA > a^4`, i.e., `81 < 84`) and coplanar SA4 atoms strictly positive;
      (3) **Corrected `B1_0_line = 0` identically** (both diagonal `294 + 0*147 = 294` and
          off-diagonal `0 + 2*147 = 294`);
      (4) `B1_triv >= 0` FOR ALL `(z0, z1, z2) ∈ Int^3` with exact rank-1 collapse `m01^2 = m00 * m11`;
      (5) Exact `B1_chi` nonnegative spectrum (`z7Trace3 M98chi = 18`, `z7E2_3 M98chi = 63`,
          `z7Det3 M98chi = 0`, `0 < 18`, `0 < 63`, `4 * 63 < 18^2`). -/
theorem f7_4ap_sos4_exact_3_7_corrected :
    let D  : Int := 7
    let A  : Int := 3
    let X3 : Int := 21
    let QA : Int := 84
    let eps : Int := QA - A * A * A * A
    (1 + 3 + 3 = 7 ∧ 3 * 3 + 4 * 3 = 21 ∧ 3 * 3 + 6 * 3 = 27) ∧
    (A * A * A * A < QA ∧
     0 < A * A * A * (D - A) - eps ∧
     0 < A * (D - A) * (D - A) * (D - A) - eps) ∧
    (2 * (D * D * A * A + 2 * D * X3 - 7 * QA) + 0 * 147 = 2 * m11 7 D A X3 QA ∧
     2 * (4 * D * X3 - 7 * QA) + 2 * 147 = 2 * m11 7 D A X3 QA) ∧
    (m01 7 D A X3 * m01 7 D A X3 = m00 D A * m11 7 D A X3 QA ∧
     ∀ z0 z1 z2 : Int, 0 <= qformM3 7 D A X3 QA z0 z1 z2) ∧
    (z7Trace3 M98chi = z7OfInt 18 ∧
     z7E2_3 M98chi = z7OfInt 63 ∧
     z7Det3 M98chi = z7OfInt 0 ∧
     0 < (18 : Int) ∧ 0 < (63 : Int) ∧ 4 * (63 : Int) < 18 * 18) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ⟨by decide, ?_⟩,
          ⟨f7_4ap_B1_chi_exact_Z7.2.1.1, f7_4ap_B1_chi_exact_Z7.2.1.2.1,
           f7_4ap_B1_chi_exact_Z7.2.1.2.2, by decide, by decide, by decide⟩⟩
  exact M3_psd_of_top2x2 7 7 3 21 84 (by decide) (by decide) (by decide)

end Erdos142.F7SOSCollapse
