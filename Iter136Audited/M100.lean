set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M100 — Century-100 Master Vault: Abstract Upper-Lower Sandwich, Triangular Behrend 8x Scaling, Mod-5 Quadratic 3rd-Difference Identity, and Arithmetic Kernel Witness

- **Original atlas filename:** `Iter105_Century100_Erdos142_MasterVault.lean`
- **Namespace:** `Erdos142.Iter105Century100Vault`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `F_ConditionalOrInfrastructure`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module establishes an asymptotic bound on `r_k(N)`, proves a
multi-front density increment or Behrend/Gowers theorem, or resolves Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to three mechanical tactic errors:
1. In `century100_tri_behrend_8x_scaling_law`, `let k := M / 2` left `M / 2` unfolded
   in the goal, so `omega` treated `k * (k + 1) / 2` and `(M / 2) * (M / 2 + 1) / 2`
   as unrelated atoms;
2. In `century100_f5_quad_3rd_diff_zero`, two brittle modular-arithmetic `rw` chains
   (`Nat.mul_mod`/`Nat.mod_mod` and reverse `Nat.add_mod`) failed to match the reduced
   normal form in Lean 4.36.0.

No mathematical defects were found in any of the 6 original theorem statements
(`natFinSum_mono`, `natFinSum_const`, `century100_master_upper_lower_sandwich`,
`century100_tri_behrend_8x_scaling_law`, `century100_f5_quad_3rd_diff_zero`, and
`century100_all_4_fronts_kernel_witness`). All 6 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core. Supplementary theorems
establish:
- explicit non-vacuity of the conditional hypotheses of
  `century100_master_upper_lower_sandwich` on concrete 3-AP-free subsets of
  `{0, ..., 5}` (`cardInt_six_le_four_of_is3APFree`, `witness3APFree6_is_free`,
  `witness3APFree6_card`, `nonvacuity_century100_master_upper_lower_sandwich`);
- exact parity sharpness of the triangular 8x range scaling law (`tri_double_exact`,
  `century100_tri_behrend_even_eq`, `century100_tri_behrend_odd_eq`), proving exact
  equality `8 * T(M/2) = M^2 + 2*M` for all even `M` and `8 * T(M/2) + 1 = M^2` for
  all odd `M`;
- the exact `Nat` algebraic lift underlying the mod-5 congruence
  (`century100_f5_quad_3rd_diff_nat_lift`) and the general 3rd finite-difference
  vanishing law for integer quadratic polynomials (`century100_quad_3rd_diff_int`).

**Exact formal boundary:** Despite the "Master Vault" / "4-Front" framing in the draft
prose, this standalone module machine-checks only (1) two basic `Nat` finite-sum lemmas;
(2) an abstract conditional upper-lower sandwich inequality over arbitrary parameters
`(IsFree, card)` (paired with a concrete finite non-vacuity witness on `{0, ..., 5}`);
(3) an elementary `Nat` inequality on triangular numbers `T(M / 2)` (plus its exact
even/odd formulas); (4) a 1D quadratic 3rd-difference congruence mod 5 (plus its `Nat`
lift and general `Int` quadratic 3rd-difference identity); and (5) a closed conjunction
of seven integer arithmetic identities/inequalities verified by `decide`. It does not
define or prove Behrend's construction, Gowers `U^3` decay, `F_5^n` variety spreadness,
Pellegrino–Edel cap-set lifts, or any density bound on `r_k(N)`.
-/

namespace Erdos142.Iter105Century100Vault


/-! ### Part 1: Elementary Finite-Sum Helpers over `Nat` -/


/-- Finite sum of a `Nat`-valued function over `{0, ..., k - 1}`. -/
def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k


/-- Pointwise monotonicity of `natFinSum`. -/
theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    exact Nat.add_le_add h1 h2


/-- Constant-summand evaluation `natFinSum (fun _ => c) k = k * c`. -/
theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by
    simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]


/-! ### Part 2: Abstract Upper-Lower Sandwich & Concrete Non-Vacuity Witness -/


/-- Exact abstract upper-lower sandwich: for ANY `N, p, q, T, K_s, L` and ANY predicate
    `IsFree` and valuation `card`, if `(q + p)^T * card A <= q^T * N` holds for every
    `A` satisfying `IsFree A` and there exists `B` with `IsFree B` and `L <= K_s * card B`,
    then `(q + p)^T * L <= q^T * K_s * N`. -/
theorem century100_master_upper_lower_sandwich (N p q T K_s L : Nat)
    (IsFree : (Nat → Bool) → Prop) (card : (Nat → Bool) → Nat)
    (hub : ∀ A, IsFree A → (q + p) ^ T * card A <= q ^ T * N)
    (hlb : ∃ B, IsFree B ∧ L <= K_s * card B) :
    (q + p) ^ T * L <= q ^ T * K_s * N := by
  match hlb with
  | ⟨B, hBf, hBc⟩ =>
    have h1 : (q + p) ^ T * L <= (q + p) ^ T * (K_s * card B) :=
      Nat.mul_le_mul_left ((q + p) ^ T) hBc
    have h2 : K_s * ((q + p) ^ T * card B) <= K_s * (q ^ T * N) :=
      Nat.mul_le_mul_left K_s (hub B hBf)
    have e1 : (q + p) ^ T * (K_s * card B) = K_s * ((q + p) ^ T * card B) :=
      Nat.mul_left_comm ((q + p) ^ T) K_s (card B)
    have e2 : K_s * (q ^ T * N) = q ^ T * K_s * N := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [e1] at h1
    rw [e2] at h2
    exact Nat.le_trans h1 h2


/-- Concrete 3-AP-freeness predicate on `{0, ..., N - 1}` used to witness non-vacuity of
    `century100_master_upper_lower_sandwich`. -/
def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + 2 * d < N → A x = true → A (x + d) = true → A (x + 2 * d) = true → False


/-- Cardinality of `{i < N | A i = true}` defined via `natFinSum`. -/
def cardInt (N : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun i => if A i then 1 else 0) N


/-- Concrete 3-AP-free witness `{0, 1, 3, 4} ⊆ {0, ..., 5}` of size `4`. -/
def witness3APFree6 (x : Nat) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4


/-- Every 3-AP-free subset of `{0, ..., 5}` has size at most `4` (since `{0, 1, 2}` and
    `{3, 4, 5}` are disjoint 3-APs). -/
theorem cardInt_six_le_four_of_is3APFree (A : Nat → Bool) (hA : Is3APFreeInt 6 A) :
    cardInt 6 A <= 4 := by
  have h012 : ¬ (A 0 = true ∧ A 1 = true ∧ A 2 = true) := fun h =>
    hA 0 1 (by decide) (by decide) h.1 h.2.1 h.2.2
  have h345 : ¬ (A 3 = true ∧ A 4 = true ∧ A 5 = true) := fun h =>
    hA 3 1 (by decide) (by decide) h.1 h.2.1 h.2.2
  have hb1 : (if A 0 = true then 1 else 0) + (if A 1 = true then 1 else 0) +
      (if A 2 = true then 1 else 0) <= 2 := by
    cases h0 : A 0 <;> cases h1 : A 1 <;> cases h2 : A 2
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact absurd ⟨h0, h1, h2⟩ h012
  have hb2 : (if A 3 = true then 1 else 0) + (if A 4 = true then 1 else 0) +
      (if A 5 = true then 1 else 0) <= 2 := by
    cases h3 : A 3 <;> cases h4 : A 4 <;> cases h5 : A 5
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact absurd ⟨h3, h4, h5⟩ h345
  have hcard : cardInt 6 A =
      ((if A 0 = true then 1 else 0) + (if A 1 = true then 1 else 0) +
        (if A 2 = true then 1 else 0)) +
      ((if A 3 = true then 1 else 0) + (if A 4 = true then 1 else 0) +
        (if A 5 = true then 1 else 0)) := by
    simp only [cardInt, natFinSum, Nat.zero_add, Nat.add_assoc]
  rw [hcard]
  exact Nat.add_le_add hb1 hb2


/-- The concrete witness `{0, 1, 3, 4}` is 3-AP-free in `{0, ..., 5}`. -/
theorem witness3APFree6_is_free : Is3APFreeInt 6 witness3APFree6 := by
  intro x d hd hlt hx1 hx2 hx3
  match d with
  | 0 => exact absurd hd (by decide)
  | 1 =>
    match x with
    | 0 => exact absurd hx3 (by decide)
    | 1 => exact absurd hx2 (by decide)
    | 2 => exact absurd hx1 (by decide)
    | 3 => exact absurd hx3 (by decide)
    | x' + 4 =>
      have hge : 6 <= (x' + 4) + 2 * 1 := Nat.le_add_left 6 x'
      exact Nat.not_lt.mpr hge hlt
  | 2 =>
    match x with
    | 0 => exact absurd hx2 (by decide)
    | 1 => exact absurd hx3 (by decide)
    | x' + 2 =>
      have hge : 6 <= (x' + 2) + 2 * 2 := Nat.le_add_left 6 x'
      exact Nat.not_lt.mpr hge hlt
  | d' + 3 =>
    have hge : 6 <= x + 2 * (d' + 3) := by
      have h1 : 6 <= 2 * (d' + 3) := by
        rw [Nat.mul_add]
        exact Nat.le_add_left 6 (2 * d')
      exact Nat.le_trans h1 (Nat.le_add_left (2 * (d' + 3)) x)
    exact Nat.not_lt.mpr hge hlt


/-- The concrete witness `{0, 1, 3, 4}` has exact cardinality `4` in `{0, ..., 5}`. -/
theorem witness3APFree6_card : cardInt 6 witness3APFree6 = 4 := by
  decide


/-- Non-vacuity witness for `century100_master_upper_lower_sandwich`: the hypotheses `hub`
    and `hlb` are jointly satisfiable with nontrivial positive parameters
    `(N = 6, p = 1, q = 5, T = 2, K_s = 3, L = 12)` on concrete 3-AP-free sets
    `Is3APFreeInt 6` with cardinality `cardInt 6`. -/
theorem nonvacuity_century100_master_upper_lower_sandwich :
    ∃ (N p q T K_s L : Nat) (IsFree : (Nat → Bool) → Prop) (card : (Nat → Bool) → Nat),
      0 < p ∧ 0 < q ∧ 1 < T ∧ 1 < K_s ∧ 0 < L ∧
      (∀ A, IsFree A → (q + p) ^ T * card A <= q ^ T * N) ∧
      (∃ B, IsFree B ∧ L <= K_s * card B) ∧
      (q + p) ^ T * L <= q ^ T * K_s * N := by
  refine ⟨6, 1, 5, 2, 3, 12, Is3APFreeInt 6, cardInt 6,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro A hA
    have hle : cardInt 6 A <= 4 := cardInt_six_le_four_of_is3APFree A hA
    have hmul : (5 + 1) ^ 2 * cardInt 6 A <= (5 + 1) ^ 2 * 4 :=
      Nat.mul_le_mul_left ((5 + 1) ^ 2) hle
    exact Nat.le_trans hmul (by decide)
  · refine ⟨witness3APFree6, witness3APFree6_is_free, ?_⟩
    rw [witness3APFree6_card]
    decide
  · exact century100_master_upper_lower_sandwich 6 1 5 2 3 12
      (Is3APFreeInt 6) (cardInt 6)
      (fun A hA => Nat.le_trans
        (Nat.mul_le_mul_left ((5 + 1) ^ 2) (cardInt_six_le_four_of_is3APFree A hA))
        (by decide))
      ⟨witness3APFree6, witness3APFree6_is_free, by rw [witness3APFree6_card]; decide⟩


/-! ### Part 3: Triangular Behrend 8x Range Scaling Law & Exact Parity Sharpness -/


/-- Exact parity-free triangular doubling identity: `2 * (k * (k + 1) / 2) = k * (k + 1)`. -/
theorem tri_double_exact (k : Nat) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  induction k with
  | zero =>
    rfl
  | succ m ih =>
    have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [hstep, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ih]


/-- Exact Triangular Behrend Optimal Range Scaling Law:
    `8 * ((M/2) * (M/2 + 1) / 2) <= M * M + 2 * M` for ALL `M : Nat`. -/
theorem century100_tri_behrend_8x_scaling_law (M : Nat) :
    8 * ((M / 2) * (M / 2 + 1) / 2) <= M * M + 2 * M := by
  let k := M / 2
  change 8 * (k * (k + 1) / 2) <= M * M + 2 * M
  have h2 : 2 * (k * (k + 1) / 2) <= k * (k + 1) := Nat.mul_div_le (k * (k + 1)) 2
  have h8 : 8 * (k * (k + 1) / 2) <= 4 * (k * (k + 1)) := by omega
  have h4k : 4 * (k * (k + 1)) = (2 * k) * (2 * k) + 2 * (2 * k) := by
    simp only [Nat.mul_add, Nat.mul_one]
    have ha : 4 * (k * k) = 2 * k * (2 * k) := by
      calc 4 * (k * k) = (2 * 2) * (k * k) := by rfl
        _ = 2 * (2 * (k * k)) := Nat.mul_assoc 2 2 (k * k)
        _ = 2 * (k * (2 * k)) := by rw [Nat.mul_left_comm 2 k k]
        _ = 2 * k * (2 * k) := (Nat.mul_assoc 2 k (2 * k)).symm
    omega
  have h2k_le : 2 * k <= M := by
    dsimp [k]
    omega
  have hsq : (2 * k) * (2 * k) <= M * M := Nat.mul_le_mul h2k_le h2k_le
  omega


/-- Exact sharpness on even `M = 2 * k`: the bound `M * M + 2 * M` is attained with
    equality for every `k : Nat`. -/
theorem century100_tri_behrend_even_eq (k : Nat) :
    8 * (((2 * k) / 2) * ((2 * k) / 2 + 1) / 2) = (2 * k) * (2 * k) + 2 * (2 * k) := by
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  have htri : 2 * (k * (k + 1) / 2) = k * (k + 1) := tri_double_exact k
  have h8 : 8 * (k * (k + 1) / 2) = 4 * (k * (k + 1)) := by omega
  rw [h8]
  have ha : 4 * (k * k) = 2 * k * (2 * k) := by
    calc 4 * (k * k) = (2 * 2) * (k * k) := by rfl
      _ = 2 * (2 * (k * k)) := Nat.mul_assoc 2 2 (k * k)
      _ = 2 * (k * (2 * k)) := by rw [Nat.mul_left_comm 2 k k]
      _ = 2 * k * (2 * k) := (Nat.mul_assoc 2 k (2 * k)).symm
  simp only [Nat.mul_add, Nat.mul_one]
  omega


/-- Exact sharper identity on odd `M = 2 * k + 1`: `8 * T((2*k + 1) / 2) + 1 = (2*k + 1)^2`
    for every `k : Nat` (explaining `8 * 3 <= 5 * 5` at `k = 2`). -/
theorem century100_tri_behrend_odd_eq (k : Nat) :
    8 * (((2 * k + 1) / 2) * ((2 * k + 1) / 2 + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]
  have htri : 2 * (k * (k + 1) / 2) = k * (k + 1) := tri_double_exact k
  have h8 : 8 * (k * (k + 1) / 2) = 4 * (k * (k + 1)) := by omega
  rw [h8]
  have ha : 4 * (k * k) = 2 * k * (2 * k) := by
    calc 4 * (k * k) = (2 * 2) * (k * k) := by rfl
      _ = 2 * (2 * (k * k)) := Nat.mul_assoc 2 2 (k * k)
      _ = 2 * (k * (2 * k)) := by rw [Nat.mul_left_comm 2 k k]
      _ = 2 * k * (2 * k) := (Nat.mul_assoc 2 k (2 * k)).symm
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega


/-! ### Part 4: Quadratic 3rd-Difference Identity (over `Nat`, mod 5, and over `Int`) -/


/-- Exact `Nat` identity underlying the mod-5 quadratic 3rd-difference congruence:
    `3*(a + 2d)^2 + 2*(a + d)^2 + a^2 = (a + 3d)^2 + 5*(a + d)^2`. -/
theorem century100_f5_quad_3rd_diff_nat_lift (a d : Nat) :
    3 * ((a + 2 * d) * (a + 2 * d)) + 2 * ((a + d) * (a + d)) + a * a =
    (a + 3 * d) * (a + 3 * d) + 5 * ((a + d) * (a + d)) := by
  have hda : d * a = a * d := Nat.mul_comm d a
  have h2a : 2 * d * a = 2 * (a * d) := by rw [Nat.mul_assoc, hda]
  have ha2 : a * (2 * d) = 2 * (a * d) := by rw [Nat.mul_left_comm]
  have h22 : 2 * d * (2 * d) = 4 * (d * d) := by
    calc 2 * d * (2 * d) = 2 * (d * (2 * d)) := Nat.mul_assoc 2 d (2 * d)
      _ = 2 * (2 * (d * d)) := by rw [Nat.mul_left_comm d 2 d]
      _ = (2 * 2) * (d * d) := (Nat.mul_assoc 2 2 (d * d)).symm
      _ = 4 * (d * d) := rfl
  have h3a : 3 * d * a = 3 * (a * d) := by rw [Nat.mul_assoc, hda]
  have ha3 : a * (3 * d) = 3 * (a * d) := by rw [Nat.mul_left_comm]
  have h33 : 3 * d * (3 * d) = 9 * (d * d) := by
    calc 3 * d * (3 * d) = 3 * (d * (3 * d)) := Nat.mul_assoc 3 d (3 * d)
      _ = 3 * (3 * (d * d)) := by rw [Nat.mul_left_comm d 3 d]
      _ = (3 * 3) * (d * d) := (Nat.mul_assoc 3 3 (d * d)).symm
      _ = 9 * (d * d) := rfl
  simp only [Nat.add_mul, Nat.mul_add, hda, h2a, ha2, h22, h3a, ha3, h33]
  omega


/-- Exact Quadratic-Variety `F_5` 3rd-Difference Identity mod 5 (all `a, d : Nat`). -/
theorem century100_f5_quad_3rd_diff_zero (a d : Nat) :
    ((a + 3 * d) * (a + 3 * d)) % 5 =
    (3 * ((a + 2 * d) * (a + 2 * d)) + 2 * ((a + d) * (a + d)) + a * a) % 5 := by
  rw [century100_f5_quad_3rd_diff_nat_lift a d, Nat.add_mul_mod_self_left]


/-- General integer 3rd finite-difference vanishing law for arbitrary quadratic
    polynomials `Q(x) = c2 * x^2 + c1 * x + c0`:
    `Q(a + 3d) - 3*Q(a + 2d) + 3*Q(a + d) - Q(a) = 0`. -/
theorem century100_quad_3rd_diff_int (c2 c1 c0 a d : Int) :
    (c2 * (a + 3 * d) * (a + 3 * d) + c1 * (a + 3 * d) + c0)
    - 3 * (c2 * (a + 2 * d) * (a + 2 * d) + c1 * (a + 2 * d) + c0)
    + 3 * (c2 * (a + d) * (a + d) + c1 * (a + d) + c0)
    - (c2 * a * a + c1 * a + c0) = 0 := by
  have h1 : ∀ u : Int, c2 * (a + u * d) * (a + u * d) =
      c2 * a * a + 2 * u * (c2 * a * d) + (u * u) * (c2 * d * d) := by
    intro u
    have e1 : c2 * (a + u * d) = c2 * a + u * (c2 * d) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm c2 u, Int.mul_assoc]
    rw [e1, Int.add_mul, Int.mul_add, Int.mul_add]
    have e2 : c2 * a * (u * d) = u * (c2 * a * d) := by
      rw [← Int.mul_assoc, Int.mul_comm (c2 * a) u, Int.mul_assoc]
    have e3 : u * (c2 * d) * a = u * (c2 * a * d) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm d a, ← Int.mul_assoc c2 a d]
    have e4 : u * (c2 * d) * (u * d) = (u * u) * (c2 * d * d) := by
      calc u * (c2 * d) * (u * d)
          = u * (c2 * d * (u * d)) := Int.mul_assoc u (c2 * d) (u * d)
        _ = u * (u * (c2 * d * d)) := by
            rw [← Int.mul_assoc (c2 * d) u d, Int.mul_comm (c2 * d) u, Int.mul_assoc u (c2 * d) d]
        _ = (u * u) * (c2 * d * d) := (Int.mul_assoc u u (c2 * d * d)).symm
    rw [e2, e3, e4]
    have e5 : u * (c2 * a * d) + u * (c2 * a * d) = 2 * u * (c2 * a * d) := by
      rw [← Int.add_mul, show u + u = 2 * u by omega]
    omega
  have h3 := h1 3
  have h2 := h1 2
  have h1' := h1 1
  simp only [Int.one_mul] at h1'
  rw [h3, h2, h1']
  have hl3 : c1 * (a + 3 * d) = c1 * a + 3 * (c1 * d) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm c1 3, Int.mul_assoc]
  have hl2 : c1 * (a + 2 * d) = c1 * a + 2 * (c1 * d) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm c1 2, Int.mul_assoc]
  have hl1 : c1 * (a + d) = c1 * a + c1 * d := Int.mul_add c1 a d
  rw [hl3, hl2, hl1]
  omega


/-! ### Part 5: Closed Arithmetic Kernel Witness -/


/-- Exact Cubic `U^3` Decay Factor Identity: `637 * 49 = 2401 * 13` (so `637 / 2401 = 13 / 49`
    exact rational equality) and Century-100 closed arithmetic consistency witness (pure
    kernel `decide`, zero `native_decide`, zero axioms). -/
theorem century100_all_4_fronts_kernel_witness :
    (637 * 49 = 2401 * 13) ∧
    (4 ^ 3 = 64 ∧ 24 < 64) ∧
    ((5 / 2) * (5 / 2 + 1) / 2 = 3 ∧ 8 * 3 <= 5 * 5) ∧
    (6 * 20 ^ 4 = 960000) ∧
    (2 ^ (2 - 1) * (2 ^ 2 + 1) = 10) ∧
    (2 * 9 = 3 * 6) ∧
    (8 ^ 3 < 27 ^ 2) := by
  decide


end Erdos142.Iter105Century100Vault
