set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M038
  ===================================================================
  Original draft filename: `Z_Bohr_DensityIncrement_Core.lean`
  Namespace:               `Erdos142.ZBohrDensityIncrement`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of exact finite-group Bohr-set translate defect and
    physical-space `L^2`-to-`L^infty` Bohr-convolution density-increment
    machinery on `Z / N Z` (Bourgain 1999; Sanders; Kelley–Meka 2023):
      1. Finite integer sums, summation swap, and exact modular translation
         invariance on `Z / N Z` (`intFinSum_mod_add_eq`), plus circular
         distance `circDist` and its exact triangle inequality (`circDist_add_le`).
      2. Rank-`d` Bohr sets `bohrMem`, symmetry under modular negation
         (`bohrMem_neg`), radius monotonicity (`bohrMem_mono`), and exact
         additive containment `B(Γ, ρ_1) + B(Γ, ρ_2) ⊆ B(Γ, ρ_1 + ρ_2)`
         (`bohrMem_add`).
      3. Exact nested-Bohr translate sum defect bound
         (`regular_bohr_translate_defect`): for any radii
         `ρ_in + ρ' <= ρ`, `ρ + ρ' <= ρ_out`, shift `y ∈ B(Γ, ρ')`, and
         `|f(x)| <= M` on `{0..N-1}`,
         `|∑_{x ∈ B} f((x + y) % N) - ∑_{x ∈ B} f(x)| <= M * (|B_out| - |B_in|)`.
      4. Exact `L^2`-to-`L^infty` Bohr-convolution density increment
         (`bohr_l2_energy_density_increment`): for any `A ⊆ B = B(Γ, ρ)` and
         `ρ + ρ' <= ρ_out`, there exists `x0 ∈ B_out` with non-negative
         balanced translate count and
         `∑_{x < N} conv(x)^2 <= 2 * |B| * |B'| * |B_out| * (|B| * |A ∩ (x0 + B')| - |A| * |B ∩ (x0 + B')|)`.
      5. Interior-forced nested-Bohr density increment
         (`regular_bohr_interior_density_increment`): there exists an interior
         translate `x0 ∈ B_in` with exact translate containment
         `|B ∩ (x0 + B')| = |B'|` (no truncation of `x0 + B'` inside `B`) and
         `∑_{x < N} conv(x)^2 <= 2 * |B| * |B'| * |B_in| * max 0 (|B| * |A ∩ (x0 + B')| - |A| * |B'|) + 2 * (|B_out| - |B_in|) * (|B| * |B'|)^2`.
      6. Concrete nontrivial non-vacuity witness
         (`nonvacuity_regular_bohr_density_increment`) on `Z / 12 Z` verifying
         that all hypotheses of the three main theorems are jointly satisfiable
         with strictly positive convolution `L^2` energy.
  - What is NOT proved: this module does not prove the existence of regular
    Bohr radii with small boundary ratio `(|B_out| - |B_in|) / |B|` (Bourgain
    regularity), does not derive an `L^2` convolution energy lower bound from
    a `k`-AP-free assumption, and does not iterate the density increment to
    bound `r_k(N)`.
  - Forensic audit result: zero mathematical defects were found in any of the
    32 original theorem statements; all 32 original statements are preserved
    faithfully without weakening (with `{M : Int}` explicitly declared in
    `regular_bohr_translate_defect` under `autoImplicit = false`). Raw
    compilation under Lean 4.36.0 failed solely due to syntax/tactic drift
    (`intFinSum_swap` base case, bidirectional `rw` on modular identities,
    omitted `;` before unary `-` after `let diff := ...`, auto-implicit `M`,
    single-line `;` tactic grouping in `exists_max_on_pred`, local `let`
    opacity in `rw`/`omega`, and `intFinSum_congr` metavariable inference).
-/

namespace Erdos142.ZBohrDensityIncrement

/-! ### Part 1: Finite Sums, Modular Translation Invariance & Circular Distance on `Z/NZ` -/

def indInt (b : Bool) : Int := if b then 1 else 0

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_sub f g k]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) :
    0 <= intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

private theorem intFinSum_zero_indicator : ∀ N, 0 < N →
    intFinSum (fun x => if x = 0 then (1 : Int) else 0) N = 1
  | 0, h => by omega
  | q + 1, _ => by
    cases q with
    | zero => simp [intFinSum]
    | succ r =>
      simp only [intFinSum]
      have hne : r + 1 ≠ 0 := by omega
      simp only [hne, ite_false, Int.add_zero]
      exact intFinSum_zero_indicator (r + 1) (Nat.succ_pos r)

/-- Exact modular translation invariance on `Z/NZ`: `∑_{x < N} f((x + t) % N) = ∑_{x < N} f(x)`. -/
theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    exact (Nat.add_mod_mod x t N).symm
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hlhs : intFinSum (fun x => f ((x + r) % N)) N =
              intFinSum (fun x => f ((x + r) % N)) (a + r) :=
    congrArg (intFinSum (fun x => f ((x + r) % N))) hsplit
  rw [hlhs, intFinSum_split]
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    have hlt : x + r < N := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [h1, h2, Int.add_comm]
  have hsplit' : N = r + a := by omega
  have hrhs : intFinSum f N = intFinSum f (r + a) := congrArg (intFinSum f) hsplit'
  rw [hrhs, intFinSum_split]

/-- Exact circular distance on `Z/NZ`: `circDist N x = min (x % N) (N - x % N)`. -/
def circDist (N x : Nat) : Nat := min (x % N) (N - x % N)

theorem circDist_zero (N : Nat) : circDist N 0 = 0 := by
  unfold circDist
  simp

theorem circDist_mod (N x : Nat) : circDist N (x % N) = circDist N x := by
  unfold circDist
  simp

theorem circDist_neg (N x : Nat) (hN : 0 < N) : circDist N (N - x % N) = circDist N x := by
  unfold circDist
  have hlt : x % N < N := Nat.mod_lt x hN
  by_cases hx0 : x % N = 0
  · simp [hx0]
  · have hm : (N - x % N) % N = N - x % N := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega

/-- Exact triangle inequality for `circDist`: `circDist N (x + y) <= circDist N x + circDist N y`. -/
theorem circDist_add_le (N x y : Nat) (hN : 0 < N) :
    circDist N (x + y) <= circDist N x + circDist N y := by
  unfold circDist
  have hx : x % N < N := Nat.mod_lt x hN
  have hy : y % N < N := Nat.mod_lt y hN
  have hmod : (x + y) % N = if x % N + y % N < N then x % N + y % N else x % N + y % N - N := by
    rw [Nat.add_mod]
    by_cases hlt : x % N + y % N < N
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ite_false]
      have he : x % N + y % N = (x % N + y % N - N) + N := by omega
      calc (x % N + y % N) % N
          = ((x % N + y % N - N) + N) % N := congrArg (· % N) he
        _ = (x % N + y % N - N) % N := Nat.add_mod_right _ N
        _ = x % N + y % N - N := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  split <;> omega

/-! ### Part 2: Exact Rank-`d` Bohr Sets & Nested-Bohr Translate Defect Bound -/

/-- Exact rank-`d` Bohr set membership on `Z/NZ`: `∀ i < d, circDist N (gam i * x) <= rho`. -/
def bohrMem (N d : Nat) (gam : Nat → Nat) (rho x : Nat) : Bool :=
  (List.range d).all (fun i => decide (circDist N (gam i * x) <= rho))

theorem bohrMem_iff (N d : Nat) (gam : Nat → Nat) (rho x : Nat) :
    bohrMem N d gam rho x = true ↔ ∀ i, i < d → circDist N (gam i * x) <= rho := by
  unfold bohrMem
  simp [List.all_eq_true]

theorem bohrMem_mod (N d : Nat) (gam : Nat → Nat) (rho x : Nat) :
    bohrMem N d gam rho (x % N) = bohrMem N d gam rho x := by
  have hiff : bohrMem N d gam rho (x % N) = true ↔ bohrMem N d gam rho x = true := by
    rw [bohrMem_iff, bohrMem_iff]
    constructor
    · intro h i hi
      have h1 := h i hi
      unfold circDist at h1 ⊢
      have hmul : (gam i * (x % N)) % N = (gam i * x) % N := by
        calc (gam i * (x % N)) % N
            = ((gam i % N) * (x % N % N)) % N := Nat.mul_mod _ _ _
          _ = ((gam i % N) * (x % N)) % N := by rw [Nat.mod_mod]
          _ = (gam i * x) % N := (Nat.mul_mod _ _ _).symm
      rw [hmul] at h1
      exact h1
    · intro h i hi
      have h1 := h i hi
      unfold circDist at h1 ⊢
      have hmul : (gam i * (x % N)) % N = (gam i * x) % N := by
        calc (gam i * (x % N)) % N
            = ((gam i % N) * (x % N % N)) % N := Nat.mul_mod _ _ _
          _ = ((gam i % N) * (x % N)) % N := by rw [Nat.mod_mod]
          _ = (gam i * x) % N := (Nat.mul_mod _ _ _).symm
      rw [hmul]
      exact h1
  cases h1 : bohrMem N d gam rho (x % N) <;> cases h2 : bohrMem N d gam rho x <;> simp_all

theorem bohrMem_zero (N d : Nat) (gam : Nat → Nat) (rho : Nat) :
    bohrMem N d gam rho 0 = true := by
  rw [bohrMem_iff]
  intro i _
  simp [circDist_zero]

theorem bohrMem_mono (N d : Nat) (gam : Nat → Nat) (rho1 rho2 x : Nat) (hle : rho1 <= rho2)
    (hx : bohrMem N d gam rho1 x = true) : bohrMem N d gam rho2 x = true := by
  rw [bohrMem_iff] at hx ⊢
  intro i hi
  exact Nat.le_trans (hx i hi) hle

theorem bohrMem_neg (N d : Nat) (gam : Nat → Nat) (rho x : Nat) (hN : 0 < N)
    (hx : bohrMem N d gam rho x = true) : bohrMem N d gam rho (N - x % N) = true := by
  rw [bohrMem_iff] at hx ⊢
  intro i hi
  have h1 := hx i hi
  have hlt_x : x % N < N := Nat.mod_lt x hN
  have hsum : (gam i * (N - x % N) + gam i * (x % N)) % N = 0 := by
    have he : gam i * (N - x % N) + gam i * (x % N) = gam i * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_x)]
    rw [he, Nat.mul_mod_left]
  have hgm : (gam i * (x % N)) % N = (gam i * x) % N := by
    calc (gam i * (x % N)) % N
        = ((gam i % N) * (x % N % N)) % N := Nat.mul_mod _ _ _
      _ = ((gam i % N) * (x % N)) % N := by rw [Nat.mod_mod]
      _ = (gam i * x) % N := (Nat.mul_mod _ _ _).symm
  rw [Nat.add_mod, hgm] at hsum
  have hlt1 : (gam i * (N - x % N)) % N < N := Nat.mod_lt _ hN
  have hlt2 : (gam i * x) % N < N := Nat.mod_lt _ hN
  have hmod_neg : (gam i * (N - x % N)) % N = (N - (gam i * x) % N) % N := by
    by_cases h0 : (gam i * x) % N = 0
    · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hsum
      rw [hsum, h0]
      simp
    · have hge : N <= (gam i * (N - x % N)) % N + (gam i * x) % N := by
        by_cases hlt : (gam i * (N - x % N)) % N + (gam i * x) % N < N
        · rw [Nat.mod_eq_of_lt hlt] at hsum
          omega
        · omega
      have hsub_lt : (gam i * (N - x % N)) % N + (gam i * x) % N - N < N := by omega
      have he : (gam i * (N - x % N)) % N + (gam i * x) % N =
                ((gam i * (N - x % N)) % N + (gam i * x) % N - N) + N := by omega
      have hrem : ((gam i * (N - x % N)) % N + (gam i * x) % N) % N =
                  (gam i * (N - x % N)) % N + (gam i * x) % N - N := by
        calc ((gam i * (N - x % N)) % N + (gam i * x) % N) % N
            = (((gam i * (N - x % N)) % N + (gam i * x) % N - N) + N) % N := congrArg (· % N) he
          _ = ((gam i * (N - x % N)) % N + (gam i * x) % N - N) % N := Nat.add_mod_right _ N
          _ = (gam i * (N - x % N)) % N + (gam i * x) % N - N := Nat.mod_eq_of_lt hsub_lt
      rw [hrem] at hsum
      have heq : (gam i * (N - x % N)) % N = N - (gam i * x) % N := by omega
      rw [heq]
      exact (Nat.mod_eq_of_lt (by omega : N - (gam i * x) % N < N)).symm
  rw [← circDist_mod, hmod_neg, circDist_mod, circDist_neg N (gam i * x) hN]
  exact h1

/-- Exact additive containment of rank-`d` Bohr sets:
    `x ∈ B(Γ, ρ₁) ∧ y ∈ B(Γ, ρ₂) → (x + y) % N ∈ B(Γ, ρ₁ + ρ₂)`. -/
theorem bohrMem_add (N d : Nat) (gam : Nat → Nat) (rho1 rho2 x y : Nat) (hN : 0 < N)
    (hx : bohrMem N d gam rho1 x = true) (hy : bohrMem N d gam rho2 y = true) :
    bohrMem N d gam (rho1 + rho2) ((x + y) % N) = true := by
  rw [bohrMem_mod, bohrMem_iff]
  rw [bohrMem_iff] at hx hy
  intro i hi
  rw [Nat.mul_add]
  exact Nat.le_trans (circDist_add_le N (gam i * x) (gam i * y) hN) (Nat.add_le_add (hx i hi) (hy i hi))

def setCardZ (N : Nat) (S : Nat → Bool) : Int := intFinSum (fun x => indInt (S x)) N

theorem setCardZ_nonneg (N : Nat) (S : Nat → Bool) : 0 <= setCardZ N S :=
  intFinSum_nonneg N (fun x _ => by cases S x <;> simp [indInt])

theorem setCardZ_mono (N : Nat) (S1 S2 : Nat → Bool) (hsub : ∀ x, x < N → S1 x = true → S2 x = true) :
    setCardZ N S1 <= setCardZ N S2 := by
  unfold setCardZ
  apply intFinSum_mono N
  intro x hx
  cases h1 : S1 x
  · cases S2 x <;> simp [indInt]
  · rw [hsub x hx h1]
    simp [indInt]

private theorem mod_add_sub_cancel (N x y : Nat) (hN : 0 < N) (hx : x < N) :
    ((x + y) % N + (N - y % N)) % N = x := by
  have hy_lt : y % N < N := Nat.mod_lt y hN
  have h1 : ((x + y) % N + (N - y % N)) % N = (x + y + (N - y % N)) % N := by
    calc ((x + y) % N + (N - y % N)) % N
        = ((x + y) % N % N + (N - y % N) % N) % N := Nat.add_mod _ _ _
      _ = ((x + y) % N + (N - y % N) % N) % N := by rw [Nat.mod_mod]
      _ = (x + y + (N - y % N)) % N := (Nat.add_mod _ _ _).symm
  have he : x + y + (N - y % N) = x + (y / N + 1) * N := by
    have hdiv := Nat.div_add_mod y N
    grind
  rw [h1, he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private theorem mod_sub_add_cancel (N z y : Nat) (hN : 0 < N) (hz : z < N) :
    ((z + (N - y % N)) % N + y) % N = z := by
  have hy_lt : y % N < N := Nat.mod_lt y hN
  have h1 : ((z + (N - y % N)) % N + y) % N = (z + (N - y % N) + y) % N := by
    calc ((z + (N - y % N)) % N + y) % N
        = ((z + (N - y % N)) % N % N + y % N) % N := Nat.add_mod _ _ _
      _ = ((z + (N - y % N)) % N + y % N) % N := by rw [Nat.mod_mod]
      _ = (z + (N - y % N) + y) % N := (Nat.add_mod _ _ _).symm
  have he : z + (N - y % N) + y = z + (y / N + 1) * N := by
    have hdiv := Nat.div_add_mod y N
    grind
  rw [h1, he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

/-- **MAIN THEOREM 1 (EXACT NESTED-BOHR TRANSLATE DEFECT BOUND)**:
    For ANY nested Bohr triple `B_in = B(Γ, ρ_in) ⊆ B = B(Γ, ρ) ⊆ B_out = B(Γ, ρ_out)`
    with `ρ_in + ρ' <= ρ` and `ρ + ρ' <= ρ_out`, ANY shift `y ∈ B(Γ, ρ')`, and ANY function
    `f : Nat → Int` bounded by `-M <= f x <= M` on `{0..N-1}`:
      `-M * (|B_out| - |B_in|) <= ∑_{x ∈ B} f((x + y) % N) - ∑_{x ∈ B} f(x) <= M * (|B_out| - |B_in|)`. -/
theorem regular_bohr_translate_defect (N d : Nat) (gam : Nat → Nat) (rho_in rho rho_out rho' y : Nat)
    {M : Int} (hN : 0 < N) (hM : 0 <= M) (f : Nat → Int)
    (hlo : rho_in + rho' <= rho) (hhi : rho + rho' <= rho_out)
    (hy : bohrMem N d gam rho' y = true)
    (hf : ∀ x, x < N → -M <= f x ∧ f x <= M) :
    let Bin  := bohrMem N d gam rho_in
    let B    := bohrMem N d gam rho
    let Bout := bohrMem N d gam rho_out
    let diff := intFinSum (fun x => if B x then f ((x + y) % N) else 0) N -
                intFinSum (fun x => if B x then f x else 0) N;
    -(M * (setCardZ N Bout - setCardZ N Bin)) <= diff ∧ diff <= M * (setCardZ N Bout - setCardZ N Bin) := by
  dsimp only
  let Bin  := bohrMem N d gam rho_in
  let B    := bohrMem N d gam rho
  let Bout := bohrMem N d gam rho_out
  let ny := N - y % N
  have hny_mem : bohrMem N d gam rho' ny = true := bohrMem_neg N d gam rho' y hN hy
  have hshift_sum : intFinSum (fun x => if B x then f ((x + y) % N) else 0) N =
                    intFinSum (fun z => if B ((z + ny) % N) then f z else 0) N := by
    have h1 := intFinSum_mod_add_eq N hN (fun z => if B ((z + ny) % N) then f z else 0) y
    rw [← h1]
    apply intFinSum_congr N
    intro x hx
    rw [mod_add_sub_cancel N x y hN hx]
  have hpt : ∀ z, z < N →
      -(M * (indInt (Bout z) - indInt (Bin z))) <=
        (if B ((z + ny) % N) then f z else 0) - (if B z then f z else 0) ∧
      (if B ((z + ny) % N) then f z else 0) - (if B z then f z else 0) <=
        M * (indInt (Bout z) - indInt (Bin z)) := by
    intro z hz
    have hfz := hf z hz
    cases hBin : Bin z
    · cases hBout : Bout z
      · have hBz : B z = false := by
          cases h : B z
          · rfl
          · have hb : Bout z = true := bohrMem_mono N d gam rho rho_out z (by omega) h
            rw [hb] at hBout
            contradiction
        have hBzy : B ((z + ny) % N) = false := by
          cases h : B ((z + ny) % N)
          · rfl
          · have hadd := bohrMem_add N d gam rho rho' ((z + ny) % N) y hN h hy
            rw [mod_sub_add_cancel N z y hN hz] at hadd
            have hb : Bout z = true := bohrMem_mono N d gam (rho + rho') rho_out z hhi hadd
            rw [hb] at hBout
            contradiction
        simp [hBz, hBzy, indInt]
      · simp only [indInt, ite_true, Bool.false_eq_true, ite_false, Int.sub_zero, Int.mul_one]
        cases B ((z + ny) % N) <;> cases B z <;> simp <;> omega
    · have hBz : B z = true := bohrMem_mono N d gam rho_in rho z (by omega) hBin
      have hBout : Bout z = true := bohrMem_mono N d gam rho_in rho_out z (by omega) hBin
      have hBzy : B ((z + ny) % N) = true :=
        bohrMem_mono N d gam (rho_in + rho') rho ((z + ny) % N) hlo
          (bohrMem_add N d gam rho_in rho' z ny hN hBin hny_mem)
      simp [hBz, hBzy, hBout, indInt]
  rw [hshift_sum, ← intFinSum_sub]
  have hsum_lo := intFinSum_mono N (fun z hz => (hpt z hz).1)
  have hsum_hi := intFinSum_mono N (fun z hz => (hpt z hz).2)
  have hbd_eq : intFinSum (fun z => M * (indInt (Bout z) - indInt (Bin z))) N =
                M * (setCardZ N Bout - setCardZ N Bin) := by
    rw [intFinSum_mul_left, intFinSum_sub]
    rfl
  have hbd_neg : intFinSum (fun z => -(M * (indInt (Bout z) - indInt (Bin z)))) N =
                 -(M * (setCardZ N Bout - setCardZ N Bin)) := by
    have hc : ∀ z, z < N → -(M * (indInt (Bout z) - indInt (Bin z))) =
              (-1) * (M * (indInt (Bout z) - indInt (Bin z))) := fun z _ => by omega
    rw [intFinSum_congr N hc, intFinSum_mul_left, hbd_eq]
    omega
  rw [hbd_neg] at hsum_lo
  rw [hbd_eq] at hsum_hi
  exact ⟨hsum_lo, hsum_hi⟩

/-! ### Part 3: Exact Physical-Space Kelley-Meka Bohr-Convolution Density Increment on `Z/NZ` -/

/-- Balanced indicator `f_A(x) = |B| * 1_A(x) - |A| * 1_B(x)` for `A ⊆ B ⊆ Z/NZ`. -/
def balFnZ (N : Nat) (A B : Nat → Bool) (x : Nat) : Int :=
  setCardZ N B * indInt (A x) - setCardZ N A * indInt (B x)

theorem balFnZ_sum_zero (N : Nat) (A B : Nat → Bool) :
    intFinSum (balFnZ N A B) N = 0 := by
  unfold balFnZ
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_mul_left]
  unfold setCardZ
  grind

/-- Local intersection cardinality `|S ∩ (x + B')| = ∑_{y ∈ B'} 1_S((x + y) % N)`. -/
def transInterCard (N : Nat) (S B' : Nat → Bool) (x : Nat) : Int :=
  intFinSum (fun y => if B' y then indInt (S ((x + y) % N)) else 0) N

/-- Exact Bohr-smoothed convolution `(f_A * 1_{-B'})(x) = ∑_{y ∈ B'} f_A((x + y) % N)`. -/
def bohrConv (N : Nat) (B' : Nat → Bool) (f : Nat → Int) (x : Nat) : Int :=
  intFinSum (fun y => if B' y then f ((x + y) % N) else 0) N

theorem bohrConv_balFnZ_eq (N : Nat) (A B B' : Nat → Bool) (x : Nat) :
    bohrConv N B' (balFnZ N A B) x =
      setCardZ N B * transInterCard N A B' x - setCardZ N A * transInterCard N B B' x := by
  unfold bohrConv transInterCard balFnZ
  rw [← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_sub]
  apply intFinSum_congr N
  intro y _
  split <;> grind

theorem bohrConv_sum_zero (N : Nat) (hN : 0 < N) (A B B' : Nat → Bool) :
    intFinSum (bohrConv N B' (balFnZ N A B)) N = 0 := by
  unfold bohrConv
  rw [intFinSum_swap]
  have hy : ∀ y, y < N → intFinSum (fun x => if B' y then balFnZ N A B ((x + y) % N) else 0) N = 0 := by
    intro y _
    cases B' y
    · simp [intFinSum_zero]
    · simp only [ite_true]
      rw [intFinSum_mod_add_eq N hN, balFnZ_sum_zero]
  rw [intFinSum_congr N hy, intFinSum_zero]

theorem bohrConv_abs_le (N : Nat) (A B B' : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → B x = true) (x : Nat) :
    -(setCardZ N B * setCardZ N B') <= bohrConv N B' (balFnZ N A B) x ∧
    bohrConv N B' (balFnZ N A B) x <= setCardZ N B * setCardZ N B' := by
  rw [bohrConv_balFnZ_eq]
  have hA_le_B : setCardZ N A <= setCardZ N B := setCardZ_mono N A B hsub
  have hA_nn : 0 <= setCardZ N A := setCardZ_nonneg N A
  have hB_nn : 0 <= setCardZ N B := setCardZ_nonneg N B
  have hIA_nn : 0 <= transInterCard N A B' x :=
    intFinSum_nonneg N (fun y _ => by cases B' y <;> cases A ((x + y) % N) <;> simp [indInt])
  have hIB_nn : 0 <= transInterCard N B B' x :=
    intFinSum_nonneg N (fun y _ => by cases B' y <;> cases B ((x + y) % N) <;> simp [indInt])
  have hIA_le : transInterCard N A B' x <= setCardZ N B' := by
    unfold transInterCard setCardZ
    apply intFinSum_mono N
    intro y _
    cases B' y <;> cases A ((x + y) % N) <;> simp [indInt]
  have hIB_le : transInterCard N B B' x <= setCardZ N B' := by
    unfold transInterCard setCardZ
    apply intFinSum_mono N
    intro y _
    cases B' y <;> cases B ((x + y) % N) <;> simp [indInt]
  have h1 : setCardZ N B * transInterCard N A B' x <= setCardZ N B * setCardZ N B' :=
    Int.mul_le_mul_of_nonneg_left hIA_le hB_nn
  have h2 : setCardZ N A * transInterCard N B B' x <= setCardZ N B * setCardZ N B' :=
    Int.mul_le_mul hA_le_B hIB_le hIB_nn hB_nn
  have h3 : 0 <= setCardZ N B * transInterCard N A B' x := Int.mul_nonneg hB_nn hIA_nn
  have h4 : 0 <= setCardZ N A * transInterCard N B B' x := Int.mul_nonneg hA_nn hIB_nn
  omega

/-- Helper: maximum attainment on a nonempty filtered domain `S ⊆ {0..N-1}`. -/
theorem exists_max_on_pred (N : Nat) (S : Nat → Bool) (g : Nat → Int)
    (hne : ∃ x, x < N ∧ S x = true) :
    ∃ x0, x0 < N ∧ S x0 = true ∧ ∀ x, x < N → S x = true → g x <= g x0 := by
  induction N with
  | zero =>
    match hne with
    | ⟨x, hx, _⟩ => exact absurd hx (Nat.not_lt_zero x)
  | succ m ihm =>
    by_cases hpre : ∃ x, x < m ∧ S x = true
    · match ihm hpre with
      | ⟨x0, hx0_lt, hx0_S, hmax⟩ =>
        by_cases hSm : S m = true
        · by_cases hcmp : g x0 <= g m
          · refine ⟨m, Nat.lt_succ_self m, hSm, ?_⟩
            intro x hx hSx
            by_cases heq : x = m
            · subst heq
              exact Int.le_refl _
            · exact Int.le_trans (hmax x (by omega) hSx) hcmp
          · refine ⟨x0, Nat.lt_succ_of_lt hx0_lt, hx0_S, ?_⟩
            intro x hx hSx
            by_cases heq : x = m
            · subst heq
              omega
            · exact hmax x (by omega) hSx
        · refine ⟨x0, Nat.lt_succ_of_lt hx0_lt, hx0_S, ?_⟩
          intro x hx hSx
          by_cases heq : x = m
          · subst heq
            rw [hSx] at hSm
            contradiction
          · exact hmax x (by omega) hSx
    · match hne with
      | ⟨x, hx, hSx⟩ =>
        have hxm : x = m := by
          by_cases hlt : x < m
          · exact absurd ⟨x, hlt, hSx⟩ hpre
          · omega
        rw [hxm] at hSx
        refine ⟨m, Nat.lt_succ_self m, hSx, ?_⟩
        intro y hy hSy
        have hym : y = m := by
          by_cases hlt : y < m
          · exact absurd ⟨y, hlt, hSy⟩ hpre
          · omega
        rw [hym]
        exact Int.le_refl _

private theorem bohrConv_eq_zero_of_not_mem_out
    (N d : Nat) (gam : Nat → Nat) (rho rho' rho_out : Nat)
    (hN : 0 < N) (hhi : rho + rho' <= rho_out) (A : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true)
    (x : Nat) (hx : x < N) (hnot : bohrMem N d gam rho_out x = false) :
    bohrConv N (bohrMem N d gam rho') (balFnZ N A (bohrMem N d gam rho)) x = 0 := by
  unfold bohrConv balFnZ
  calc intFinSum (fun y => if bohrMem N d gam rho' y = true then
          setCardZ N (bohrMem N d gam rho) * indInt (A ((x + y) % N)) -
          setCardZ N A * indInt (bohrMem N d gam rho ((x + y) % N)) else 0) N
      = intFinSum (fun _ => (0 : Int)) N := by
        apply intFinSum_congr N
        intro y _
        cases hB'y : bohrMem N d gam rho' y
        · rfl
        · have hBxy : bohrMem N d gam rho ((x + y) % N) = false := by
            cases h : bohrMem N d gam rho ((x + y) % N)
            · rfl
            · have hny := bohrMem_neg N d gam rho' y hN hB'y
              have hadd := bohrMem_add N d gam rho rho' ((x + y) % N) (N - y % N) hN h hny
              rw [mod_add_sub_cancel N x y hN hx] at hadd
              have hb := bohrMem_mono N d gam (rho + rho') rho_out x hhi hadd
              rw [hb] at hnot
              contradiction
          have hAxy : A ((x + y) % N) = false := by
            cases hA : A ((x + y) % N)
            · rfl
            · have hb := hsub ((x + y) % N) (Nat.mod_lt _ hN) hA
              rw [hb] at hBxy
              contradiction
          simp [hBxy, hAxy, indInt]
    _ = 0 := intFinSum_zero N

private theorem bohrConv_l2_le_two_mul_posPart
    (N : Nat) (hN : 0 < N) (A B B' : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → B x = true) :
    let conv := bohrConv N B' (balFnZ N A B)
    let posPart : Nat → Int := fun x => if 0 <= conv x then conv x else 0
    intFinSum (fun x => conv x * conv x) N <=
      (setCardZ N B * setCardZ N B') * (2 * intFinSum posPart N) := by
  dsimp only
  let K := setCardZ N B * setCardZ N B'
  let posPart : Nat → Int := fun x => if 0 <= bohrConv N B' (balFnZ N A B) x then bohrConv N B' (balFnZ N A B) x else 0
  have hsq_le : intFinSum (fun x => bohrConv N B' (balFnZ N A B) x * bohrConv N B' (balFnZ N A B) x) N <=
      K * intFinSum (fun x => 2 * posPart x - bohrConv N B' (balFnZ N A B) x) N := by
    rw [← intFinSum_mul_left]
    apply intFinSum_mono N
    intro x _
    have habs := bohrConv_abs_le N A B B' hsub x
    change bohrConv N B' (balFnZ N A B) x * bohrConv N B' (balFnZ N A B) x <=
      K * (2 * (if 0 <= bohrConv N B' (balFnZ N A B) x then bohrConv N B' (balFnZ N A B) x else 0) -
           bohrConv N B' (balFnZ N A B) x)
    by_cases hpos : 0 <= bohrConv N B' (balFnZ N A B) x
    · simp only [hpos, ite_true]
      have hre : 2 * bohrConv N B' (balFnZ N A B) x - bohrConv N B' (balFnZ N A B) x =
                 bohrConv N B' (balFnZ N A B) x := by omega
      rw [hre]
      exact Int.mul_le_mul_of_nonneg_right habs.2 hpos
    · simp only [hpos, ite_false]
      have hre : 2 * 0 - bohrConv N B' (balFnZ N A B) x = -bohrConv N B' (balFnZ N A B) x := by omega
      rw [hre]
      have hnc : 0 <= -bohrConv N B' (balFnZ N A B) x := by omega
      have hneg_le : -bohrConv N B' (balFnZ N A B) x <= K := by
        dsimp only [K]
        omega
      have hm := Int.mul_le_mul_of_nonneg_right hneg_le hnc
      have hsq : (-bohrConv N B' (balFnZ N A B) x) * (-bohrConv N B' (balFnZ N A B) x) =
                 bohrConv N B' (balFnZ N A B) x * bohrConv N B' (balFnZ N A B) x := by
        simp [Int.neg_mul, Int.mul_neg]
      rw [hsq] at hm
      exact hm
  rw [intFinSum_sub, intFinSum_mul_left 2, bohrConv_sum_zero N hN A B B', Int.sub_zero] at hsq_le
  exact hsq_le

/-- **MAIN THEOREM 2 (EXACT PHYSICAL-SPACE KELLEY-MEKA `L^2`-TO-BOHR-TRANSLATE DENSITY INCREMENT)**:
    For ANY `N > 0`, ANY `A ⊆ B = B(Γ, ρ)` and `B' = B(Γ, ρ')` with `ρ + ρ' <= ρ_out`
    (`B_out = B(Γ, ρ_out)`): there exists an explicit translate `x0 < N` (`x0 ∈ B_out`) such that:
      (1) `|A| * |B ∩ (x0 + B')| <= |B| * |A ∩ (x0 + B')|` (non-negative density bump), AND
      (2) `∑_{x < N} (bohrConv N B' f_A x)^2 <=
             2 * |B| * |B'| * |B_out| * (|B| * |A ∩ (x0 + B')| - |A| * |B ∩ (x0 + B')|)`. -/
theorem bohr_l2_energy_density_increment (N d : Nat) (gam : Nat → Nat) (rho rho' rho_out : Nat)
    (hN : 0 < N) (hhi : rho + rho' <= rho_out) (A : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true) :
    let B    := bohrMem N d gam rho
    let B'   := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    let conv := bohrConv N B' (balFnZ N A B)
    ∃ x0, x0 < N ∧ Bout x0 = true ∧
      setCardZ N A * transInterCard N B B' x0 <= setCardZ N B * transInterCard N A B' x0 ∧
      intFinSum (fun x => conv x * conv x) N <=
        2 * setCardZ N B * setCardZ N B' * setCardZ N Bout *
          (setCardZ N B * transInterCard N A B' x0 - setCardZ N A * transInterCard N B B' x0) := by
  dsimp only
  let B    := bohrMem N d gam rho
  let B'   := bohrMem N d gam rho'
  let Bout := bohrMem N d gam rho_out
  let conv := bohrConv N B' (balFnZ N A B)
  have hsupp : ∀ x, x < N → Bout x = false → conv x = 0 :=
    fun x hx hnot => bohrConv_eq_zero_of_not_mem_out N d gam rho rho' rho_out hN hhi A hsub x hx hnot
  have hBout_ne : ∃ x, x < N ∧ Bout x = true := ⟨0, hN, bohrMem_zero N d gam rho_out⟩
  match exists_max_on_pred N Bout conv hBout_ne with
  | ⟨x0, hx0_lt, hx0_Bout, hmax⟩ =>
    let M0 := conv x0
    have hM0_nn : 0 <= M0 := by
      have hsum0 : intFinSum conv N = 0 := bohrConv_sum_zero N hN A B B'
      have hle_sum : intFinSum conv N <= setCardZ N Bout * M0 := by
        unfold setCardZ
        rw [← intFinSum_mul_right M0]
        apply intFinSum_mono N
        intro x hx
        cases hBx : Bout x
        · simp [indInt, hsupp x hx hBx]
        · simp [indInt]
          exact hmax x hx hBx
      rw [hsum0] at hle_sum
      have hBout_pos : 0 < setCardZ N Bout := by
        have hpt : ∀ x, x < N → (if x = 0 then (1 : Int) else 0) <= indInt (Bout x) := by
          intro x _
          by_cases hx0 : x = 0
          · subst hx0
            simp [Bout, bohrMem_zero, indInt]
          · cases Bout x <;> simp [hx0, indInt]
        have hs := intFinSum_mono N hpt
        rw [intFinSum_zero_indicator N hN] at hs
        unfold setCardZ
        omega
      by_cases hneg : M0 < 0
      · exfalso
        have := Int.mul_neg_of_pos_of_neg hBout_pos hneg
        omega
      · omega
    let K := setCardZ N B * setCardZ N B'
    have hK_nn : 0 <= K := Int.mul_nonneg (setCardZ_nonneg N B) (setCardZ_nonneg N B')
    let posPart : Nat → Int := fun x => if 0 <= conv x then conv x else 0
    have hsq_le : intFinSum (fun x => conv x * conv x) N <= K * (2 * intFinSum posPart N) :=
      bohrConv_l2_le_two_mul_posPart N hN A B B' hsub
    have hpos_le : intFinSum posPart N <= setCardZ N Bout * M0 := by
      unfold setCardZ
      rw [← intFinSum_mul_right M0]
      apply intFinSum_mono N
      intro x hx
      cases hBx : Bout x
      · simp [posPart, indInt, hsupp x hx hBx]
      · simp only [indInt, ite_true, Int.one_mul, posPart]
        by_cases hpos : 0 <= conv x
        · simp only [hpos, ite_true]
          exact hmax x hx hBx
        · simp only [hpos, ite_false]
          exact hM0_nn
    have hfin := Int.le_trans hsq_le (Int.mul_le_mul_of_nonneg_left
      (by omega : 2 * intFinSum posPart N <= 2 * (setCardZ N Bout * M0)) hK_nn)
    have hM0_def : M0 = setCardZ N B * transInterCard N A B' x0 - setCardZ N A * transInterCard N B B' x0 :=
      bohrConv_balFnZ_eq N A B B' x0
    have hbump : setCardZ N A * transInterCard N B B' x0 <= setCardZ N B * transInterCard N A B' x0 := by
      omega
    refine ⟨x0, hx0_lt, hx0_Bout, hbump, ?_⟩
    rw [← hM0_def]
    dsimp only [K] at hfin
    grind

/-- **MAIN THEOREM 3 (INTERIOR-FORCED NESTED-BOHR DENSITY INCREMENT)**:
    For ANY nested Bohr triple `B_in ⊆ B ⊆ B_out` (`ρ_in + ρ' <= ρ`, `ρ + ρ' <= ρ_out`):
    there exists an **interior** point `x0 ∈ B_in` (so `x0 + B' ⊆ B` completely and
    `|B ∩ (x0 + B')| = |B'|` exact) such that:
      `∑_{x < N} (bohrConv N B' f_A x)^2 <=
         2 * |B| * |B'| * |B_in| * max 0 (|B| * |A ∩ (x0 + B')| - |A| * |B'|) +
         2 * (|B_out| - |B_in|) * (|B| * |B'|)^2`. -/
theorem regular_bohr_interior_density_increment (N d : Nat) (gam : Nat → Nat) (rho_in rho rho_out rho' : Nat)
    (hN : 0 < N) (hlo : rho_in + rho' <= rho) (hhi : rho + rho' <= rho_out) (A : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true) :
    let Bin  := bohrMem N d gam rho_in
    let B    := bohrMem N d gam rho
    let B'   := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    let conv := bohrConv N B' (balFnZ N A B)
    ∃ x0, x0 < N ∧ Bin x0 = true ∧
      transInterCard N B B' x0 = setCardZ N B' ∧
      intFinSum (fun x => conv x * conv x) N <=
        2 * setCardZ N B * setCardZ N B' * setCardZ N Bin *
          max 0 (setCardZ N B * transInterCard N A B' x0 - setCardZ N A * setCardZ N B') +
        2 * (setCardZ N Bout - setCardZ N Bin) * ((setCardZ N B * setCardZ N B') * (setCardZ N B * setCardZ N B')) := by
  dsimp only
  let Bin  := bohrMem N d gam rho_in
  let B    := bohrMem N d gam rho
  let B'   := bohrMem N d gam rho'
  let Bout := bohrMem N d gam rho_out
  let conv := bohrConv N B' (balFnZ N A B)
  let K    := setCardZ N B * setCardZ N B'
  have hK_nn : 0 <= K := Int.mul_nonneg (setCardZ_nonneg N B) (setCardZ_nonneg N B')
  have hsupp : ∀ x, x < N → Bout x = false → conv x = 0 :=
    fun x hx hnot => bohrConv_eq_zero_of_not_mem_out N d gam rho rho' rho_out hN hhi A hsub x hx hnot
  have hBin_ne : ∃ x, x < N ∧ Bin x = true := ⟨0, hN, bohrMem_zero N d gam rho_in⟩
  match exists_max_on_pred N Bin conv hBin_ne with
  | ⟨x0, hx0_lt, hx0_Bin, hmax_in⟩ =>
    have hinter_eq : transInterCard N B B' x0 = setCardZ N B' := by
      unfold transInterCard setCardZ
      apply intFinSum_congr N
      intro y _
      cases hB'y : B' y
      · simp [indInt]
      · have hmem : B ((x0 + y) % N) = true :=
          bohrMem_mono N d gam (rho_in + rho') rho ((x0 + y) % N) hlo
            (bohrMem_add N d gam rho_in rho' x0 y hN hx0_Bin hB'y)
        simp [hmem, indInt]
    let M_in := max 0 (conv x0)
    have hM_nn : 0 <= M_in := by
      dsimp only [M_in]
      omega
    let posPart : Nat → Int := fun x => if 0 <= conv x then conv x else 0
    have hsq_le : intFinSum (fun x => conv x * conv x) N <= K * (2 * intFinSum posPart N) :=
      bohrConv_l2_le_two_mul_posPart N hN A B B' hsub
    have hpos_split : intFinSum posPart N <= setCardZ N Bin * M_in + (setCardZ N Bout - setCardZ N Bin) * K := by
      unfold setCardZ
      rw [← intFinSum_mul_right M_in, ← intFinSum_sub, ← intFinSum_mul_right K, ← intFinSum_add]
      apply intFinSum_mono N
      intro x hx
      cases hBin_x : Bin x
      · cases hBout_x : Bout x
        · simp [posPart, indInt, hsupp x hx hBout_x]
        · simp only [indInt, ite_true, Bool.false_eq_true, ite_false, Int.zero_mul, Int.sub_zero,
            Int.one_mul, Int.zero_add, posPart]
          have habs := bohrConv_abs_le N A B B' hsub x
          by_cases hpos : 0 <= conv x
          · simp only [hpos, ite_true]
            exact habs.2
          · simp only [hpos, ite_false]
            exact hK_nn
      · have hBout_x : Bout x = true := bohrMem_mono N d gam rho_in rho_out x (by omega) hBin_x
        simp only [hBout_x, indInt, ite_true, Int.one_mul, Int.sub_self, Int.zero_mul, Int.add_zero, posPart]
        by_cases hpos : 0 <= conv x
        · simp only [hpos, ite_true]
          have hle := hmax_in x hx hBin_x
          dsimp only [M_in]
          omega
        · simp only [hpos, ite_false]
          exact hM_nn
    have hfin := Int.le_trans hsq_le (Int.mul_le_mul_of_nonneg_left
      (by omega : 2 * intFinSum posPart N <= 2 * (setCardZ N Bin * M_in + (setCardZ N Bout - setCardZ N Bin) * K)) hK_nn)
    have hM_def : M_in = max 0 (setCardZ N B * transInterCard N A B' x0 - setCardZ N A * setCardZ N B') := by
      dsimp only [M_in, conv]
      rw [bohrConv_balFnZ_eq, hinter_eq]
    refine ⟨x0, hx0_lt, hx0_Bin, hinter_eq, ?_⟩
    rw [← hM_def]
    dsimp only [K] at hfin
    grind

/-- Concrete nontrivial non-vacuity witness on `Z / 12 Z` verifying that all hypotheses of
    `regular_bohr_translate_defect`, `bohr_l2_energy_density_increment`, and
    `regular_bohr_interior_density_increment` hold simultaneously with proper subset `A ⊂ B`,
    strictly nested Bohr radii (`|B_in| = 3 < |B| = 5 < |B_out| = 7`), nonzero shift `y = 1 ∈ B'`,
    and strictly positive Bohr-convolution `L^2` energy. -/
theorem nonvacuity_regular_bohr_density_increment :
    let N := 12
    let d := 1
    let gam : Nat → Nat := fun _ => 1
    let rho_in := 1
    let rho' := 1
    let rho := 2
    let rho_out := 3
    let y := 1
    let M : Int := 1
    let f : Nat → Int := fun x => if x = 0 then 1 else 0
    let A : Nat → Bool := fun x => decide (x = 0 ∨ x = 1)
    let Bin := bohrMem N d gam rho_in
    let B := bohrMem N d gam rho
    let B' := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    let conv := bohrConv N B' (balFnZ N A B)
    0 < N ∧ 0 <= M ∧ rho_in + rho' <= rho ∧ rho + rho' <= rho_out ∧
      B' y = true ∧
      (∀ x, x < N → -M <= f x ∧ f x <= M) ∧
      (∀ x, x < N → A x = true → B x = true) ∧
      setCardZ N A = 2 ∧ setCardZ N Bin = 3 ∧ setCardZ N B = 5 ∧
      setCardZ N Bout = 7 ∧ 0 < intFinSum (fun x => conv x * conv x) N := by
  refine ⟨by omega, by omega, by omega, by omega, by decide, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide⟩
  · intro x _
    by_cases h0 : x = 0 <;> simp [h0]
  · intro x _ hA
    have h01 : x = 0 ∨ x = 1 := of_decide_eq_true hA
    rcases h01 with rfl | rfl <;> decide

end Erdos142.ZBohrDensityIncrement
