set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M043
  ===================================================================
  Original atlas filename: `Z_3AP_Bohr_Roth_Bridge.lean`
  Namespace:               `Erdos142.Z3APBohrRoth`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module resolves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0 Core
    formalization of exact Bohr-localized pair-count, variance-amplification,
    and 3-AP-free restricted-energy excess inequalities on `Z / N Z`:
      1. Exact finite sums over `Int`, 1D integer Cauchy–Schwarz (`int_cs_1d`),
         modular shift invariance (`intFinSum_mod_add_eq`), and exact modular
         arithmetic on `Z / N Z` (`zAdd`, `zSub`, `zHalf`, and odd-modulus
         halving/injectivity `mul2_zHalf_of_odd`, `mul2_inj_of_odd`).
      2. Exact circular distance `circDist` on `Z / N Z` (symmetry and
         triangle inequality `circDist_add_le`) and rank-`d` Bohr sets
         `bohrMem N d gam rho` (closure under negation, addition, subtraction,
         and radius monotonicity).
      3. Bohr-localized pair lower bound (`bohr_pair_count_lower_bound`):
         for odd `N > 0`, `2 * rho_h <= rho'`, `rho + rho' <= rho_out`, and
         `A ⊆ B(Γ, rho)`,
           `|A|^2 * |B_h| <= |B_out| * P_{B'}(A)`.
         (Note: `hodd : N % 2 = 1` is preserved verbatim from the original
         statement; the proof only requires `0 < N`, which follows from `hodd`.)
      4. Physical-space two-cell variance amplification
         (`bohr_3ap_variance_amplification`): for `N > 0`, `rho + rho' <= rho_out`,
         and `A ⊆ B(Γ, rho)`,
           `(|A| * P_{B'}(A) - |B_out| * T_{3, B'}(A))^2
              <= |A| * (|B_out| - |A|) * (|B_out| * E_{B'}(A) - P_{B'}(A)^2)`.
      5. 3-AP-free Bohr restricted-energy excess
         (`bohr_3ap_free_energy_excess`): whenever `A ⊆ B(Γ, rho)` is
         3-AP-free on `Z / N Z` (`Is3APFreeZ N A`), `T_{3, B'}(A) = |A|` and
           `|A|^2 * (P_{B'}(A) - |B_out|)^2
              <= |A| * (|B_out| - |A|) * (|B_out| * E_{B'}(A) - P_{B'}(A)^2)`.
      6. Concrete non-vacuity witnesses (`nonvacuity_bohr_roth_bridge` and
         `nonvacuity_3ap_free_positive_excess`) on `Z / 11 Z` with the
         3-AP-free set `A = {1, 2, 9, 10}` confirming joint satisfiability
         for both a nontrivial rank-1 Bohr set (`|A| = 4`, `|B_h| = 3`,
         `|B'| = 5`, `|B_out| = 9`, `P = 8`, `T = 4`, `E = 20`) and a
         strictly positive excess regime (`P = 16 > 11 = |B_out|`, `E = 36`).
  - What is NOT proved: Bohr-set regularization (Bourgain regularity),
    almost-periodicity / spectral energy-to-density conversion, density
    increment iteration, and asymptotic bounds on `r_3(N)` or `r_k(N)` are
    not formalized in this module.
  - Forensic audit result: zero mathematical defects were found in any of the
    35 original theorem statements; all 35 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 tactic/elaboration drift (`intFinSum_swap` 0-case
    induction, `intFinSum_indicator` / `hCA_supp` / `hR_supp` metavariable in
    `intFinSum_congr`, `Int.le_total 1 S` and semicolon chaining in `int_cs_1d`
    and `intFinSum_split`, `conv => lhs; rw [hsplit]` rewriting `% N` inside
    `intFinSum_mod_add_eq`, `rw [he]` rewriting both sides in `circDist_add_le`,
    nonlinear modular `omega` in `bohrMem_neg`, `rw [intFinSum_swap]` matching
    LHS instead of RHS in `bohr_pair_count_lower_bound`, inline `· ...; · ...`
    bullet parsing, and `let`-binding unfolding of `Bout`/`R`).
-/

namespace Erdos142.Z3APBohrRoth

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact Modular Arithmetic on `Z/NZ` -/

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

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then g i else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-- Exact 1D integer Cauchy-Schwarz (zero induction via discriminant). -/
theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => int_sq_nonneg (t * a i + s * b i))
    have he : intFinSum (fun i => (t * a i + s * b i) * (t * a i + s * b i)) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            (t * a i + s * b i) * (t * a i + s * b i) =
            (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i)),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_mod x (t % N), Nat.mod_mod, ← Nat.add_mod]
  rw [hrew]
  let a := N - r
  have hsplit1 : N = a + r := by omega
  have hsplit2 : N = r + a := by omega
  have hLsplit :
      intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    have hs := intFinSum_split (fun x => f ((x + r) % N)) a r
    rw [← hsplit1] at hs
    exact hs
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hRsplit : intFinSum f N = intFinSum f r + intFinSum (fun i => f (r + i)) a := by
    have hs := intFinSum_split f r a
    rw [← hsplit2] at hs
    exact hs
  rw [hLsplit, h1, h2, Int.add_comm, hRsplit]

/-- Modular subtraction on `Z/NZ`: `(a + (N - b % N)) % N`. -/
def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N
def zAdd (N a b : Nat) : Nat := (a + b) % N
def zHalf (N x : Nat) : Nat := (x * ((N + 1) / 2)) % N

theorem zSub_lt (N a b : Nat) (hN : 0 < N) : zSub N a b < N := Nat.mod_lt _ hN
theorem zAdd_lt (N a b : Nat) (hN : 0 < N) : zAdd N a b < N := Nat.mod_lt _ hN
theorem zHalf_lt (N x : Nat) (hN : 0 < N) : zHalf N x < N := Nat.mod_lt _ hN

theorem zAdd_zSub_cancel (N a b : Nat) (hN : 0 < N) (ha : a < N) :
    zAdd N (zSub N a b) b = a := by
  unfold zAdd zSub
  have hb : b % N < N := Nat.mod_lt b hN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he : a + (N - b % N) + b = a + (b / N + 1) * N := by
    have := Nat.div_add_mod b N
    grind
  rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem zSub_zAdd_cancel (N a b : Nat) (hN : 0 < N) (ha : a < N) :
    zSub N (zAdd N a b) b = a := by
  unfold zSub zAdd
  have hb : b % N < N := Nat.mod_lt b hN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he : a + b + (N - b % N) = a + (b / N + 1) * N := by
    have := Nat.div_add_mod b N
    grind
  rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem mul2_zHalf_of_odd (N x : Nat) (hodd : N % 2 = 1) : (2 * zHalf N x) % N = x % N := by
  unfold zHalf
  have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hre : 2 * (x * ((N + 1) / 2)) = x + x * N := by grind
  rw [hre, Nat.add_mul_mod_self_right]

theorem mul2_inj_of_odd (N a b : Nat) (hodd : N % 2 = 1) (ha : a < N) (hb : b < N)
    (heq : (2 * a) % N = (2 * b) % N) : a = b := by
  have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
  have h1 : ((2 * a) % N * ((N + 1) / 2)) % N = a := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hre : 2 * a * ((N + 1) / 2) = a + a * N := by grind
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h1b : ((2 * b) % N * ((N + 1) / 2)) % N = b := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hre : 2 * b * ((N + 1) / 2) = b + b * N := by grind
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [← h1, heq, h1b]

/-! ### Part 2: Exact Rank-`d` Bohr Sets & Bohr-Localized Pair Lower Bound on `Z/NZ` -/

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
  · rw [Nat.mod_eq_of_lt (by omega : N - x % N < N)]
    omega

theorem circDist_add_le (N x y : Nat) (hN : 0 < N) :
    circDist N (x + y) <= circDist N x + circDist N y := by
  unfold circDist
  have hx := Nat.mod_lt x hN
  have hy := Nat.mod_lt y hN
  have hmod : (x + y) % N = if x % N + y % N < N then x % N + y % N else x % N + y % N - N := by
    rw [Nat.add_mod]
    by_cases hlt : x % N + y % N < N
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ite_false]
      rw [Nat.mod_eq_sub_mod (by omega : N <= x % N + y % N), Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  split <;> omega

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
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h1
      exact h1
    · intro h i hi
      have h1 := h i hi
      unfold circDist at h1 ⊢
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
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
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod, hgm] at hsum
  have hlt1 := Nat.mod_lt (gam i * (N - x % N)) hN
  have hlt2 := Nat.mod_lt (gam i * x) hN
  have hcd : circDist N (gam i * (N - x % N)) = circDist N (gam i * x) := by
    by_cases h0 : (gam i * x) % N = 0
    · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hsum
      unfold circDist
      rw [hsum, h0]
    · have hge : N <= (gam i * (N - x % N)) % N + (gam i * x) % N := by
        by_cases hlt : (gam i * (N - x % N)) % N + (gam i * x) % N < N
        · rw [Nat.mod_eq_of_lt hlt] at hsum
          omega
        · omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum
      have heq : (gam i * (N - x % N)) % N = N - (gam i * x) % N := by omega
      unfold circDist
      rw [heq]
      omega
  rw [hcd]
  exact h1

theorem bohrMem_add (N d : Nat) (gam : Nat → Nat) (rho1 rho2 x y : Nat) (hN : 0 < N)
    (hx : bohrMem N d gam rho1 x = true) (hy : bohrMem N d gam rho2 y = true) :
    bohrMem N d gam (rho1 + rho2) (zAdd N x y) = true := by
  unfold zAdd
  rw [bohrMem_mod, bohrMem_iff]
  rw [bohrMem_iff] at hx hy
  intro i hi
  rw [Nat.mul_add]
  exact Nat.le_trans (circDist_add_le N (gam i * x) (gam i * y) hN) (Nat.add_le_add (hx i hi) (hy i hi))

theorem bohrMem_sub (N d : Nat) (gam : Nat → Nat) (rho1 rho2 x y : Nat) (hN : 0 < N)
    (hx : bohrMem N d gam rho1 x = true) (hy : bohrMem N d gam rho2 y = true) :
    bohrMem N d gam (rho1 + rho2) (zSub N x y) = true :=
  bohrMem_add N d gam rho1 rho2 x (N - y % N) hN hx (bohrMem_neg N d gam rho2 y hN hy)

def setCardZ (N : Nat) (S : Nat → Bool) : Int := intFinSum (fun x => indInt (S x)) N

/-- Exact `B'`-localized midpoint representation count `R_A(u) = #{y ∈ B' : u - y ∈ A ∧ u + y ∈ A}`. -/
def midRepZ (N : Nat) (A B' : Nat → Bool) (u : Nat) : Int :=
  intFinSum (fun y => if B' y && A (zSub N u y) && A (zAdd N u y) then 1 else 0) N

/-- Exact `B'`-localized pair count `P_{B'}(A) = ∑_{u < N} R_A(u)`, 3-AP count `T_{3,B'}(A) = ∑_{u ∈ A} R_A(u)`,
    and restricted additive energy `E_{B'}(A) = ∑_{u < N} R_A(u)^2`. -/
def pairCountZ (N : Nat) (A B' : Nat → Bool) : Int := intFinSum (midRepZ N A B') N

def ap3CountZ (N : Nat) (A B' : Nat → Bool) : Int :=
  intFinSum (fun u => if A u then midRepZ N A B' u else 0) N

def restEnergyZ (N : Nat) (A B' : Nat → Bool) : Int :=
  intFinSum (fun u => midRepZ N A B' u * midRepZ N A B' u) N

/-- **MAIN THEOREM 1 (EXACT BOHR-LOCALIZED PAIR LOWER BOUND ON `Z/NZ`)**:
    For EVERY odd `N > 0`, EVERY `A ⊆ B = B(Γ, ρ)`, `B_h = B(Γ, ρ_h)`, `B' = B(Γ, ρ')`,
    `B_out = B(Γ, ρ_out)` with `2 * ρ_h <= ρ'` and `ρ + ρ' <= ρ_out`:
      `|A|^2 * |B_h| <= |B_out| * P_{B'}(A)`. -/
theorem bohr_pair_count_lower_bound (N d : Nat) (gam : Nat → Nat) (rho rho_h rho' rho_out : Nat)
    (hodd : N % 2 = 1) (h2h : rho_h + rho_h <= rho') (hhi : rho + rho' <= rho_out)
    (A : Nat → Bool) (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true) :
    let Bh   := bohrMem N d gam rho_h
    let B'   := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    setCardZ N A * setCardZ N A * setCardZ N Bh <= setCardZ N Bout * pairCountZ N A B' := by
  dsimp only
  have hN : 0 < N := by omega
  let Bh   := bohrMem N d gam rho_h
  let B'   := bohrMem N d gam rho'
  let Bout := bohrMem N d gam rho_out
  -- Define `C_A(x) = ∑_{z ∈ Bh} 1_A(x + 2z)` (supported on `Bout` since `2*Bh <= B'` and `B - B' <= Bout`).
  let CA : Nat → Int := fun x => intFinSum (fun z => if Bh z && A (zAdd N x (2 * z)) then 1 else 0) N
  have hCA_sum : intFinSum CA N = setCardZ N A * setCardZ N Bh := by
    unfold CA
    rw [intFinSum_swap]
    have hz : ∀ z, z < N → intFinSum (fun x => if Bh z && A (zAdd N x (2 * z)) then (1 : Int) else 0) N =
                           indInt (Bh z) * setCardZ N A := by
      intro z _
      cases hBh : Bh z
      · simp [indInt, intFinSum_zero]
      · simp only [Bool.true_and, indInt, ite_true, Int.one_mul]
        unfold setCardZ zAdd
        exact intFinSum_mod_add_eq N hN (fun u => indInt (A u)) (2 * z)
    rw [intFinSum_congr N hz, intFinSum_mul_right]
    unfold setCardZ
    grind
  have hCA_supp : ∀ x, x < N → Bout x = false → CA x = 0 := by
    intro x hx hnot
    unfold CA
    calc intFinSum (fun z => if (Bh z && A (zAdd N x (2 * z))) = true then (1 : Int) else 0) N
        = intFinSum (fun _ => (0 : Int)) N := intFinSum_congr N (fun z _ => by
            cases hBh : Bh z
            · simp
            · cases hA : A (zAdd N x (2 * z))
              · simp
              · exfalso
                have hB1 : bohrMem N d gam rho (zAdd N x (2 * z)) = true :=
                  hsub _ (zAdd_lt N _ _ hN) hA
                have h2z : B' (zAdd N z z) = true :=
                  bohrMem_mono N d gam (rho_h + rho_h) rho' _ h2h
                    (bohrMem_add N d gam rho_h rho_h z z hN hBh hBh)
                have hsub_x : zSub N (zAdd N x (2 * z)) (zAdd N z z) = x := by
                  have he : (x + 2 * z) % N = zAdd N x (zAdd N z z) := by
                    unfold zAdd
                    rw [Nat.add_mod x ((z + z) % N), Nat.mod_mod, ← Nat.add_mod]
                    congr 1
                    omega
                  rw [show zAdd N x (2 * z) = zAdd N x (zAdd N z z) from he]
                  exact zSub_zAdd_cancel N x (zAdd N z z) hN hx
                have hBout_x : Bout x = true :=
                  bohrMem_mono N d gam (rho + rho') rho_out x hhi
                    (by rw [← hsub_x]; exact bohrMem_sub N d gam rho rho' _ _ hN hB1 h2z)
                rw [hBout_x] at hnot
                contradiction)
      _ = 0 := intFinSum_zero N
  -- Step 1: CS over `x ∈ Bout`: `(|A| * |Bh|)^2 <= |Bout| * ∑_{x < N} CA(x)^2`.
  have hcs1 : (setCardZ N A * setCardZ N Bh) * (setCardZ N A * setCardZ N Bh) <=
              setCardZ N Bout * intFinSum (fun x => CA x * CA x) N := by
    have h1 := int_cs_1d (fun x => indInt (Bout x)) CA N
    have hL : intFinSum (fun x => indInt (Bout x) * CA x) N = setCardZ N A * setCardZ N Bh := by
      rw [← hCA_sum]
      apply intFinSum_congr N
      intro x hx
      cases hB : Bout x
      · simp [indInt, hCA_supp x hx hB]
      · simp [indInt]
    have hR1 : intFinSum (fun x => indInt (Bout x) * indInt (Bout x)) N = setCardZ N Bout := by
      unfold setCardZ
      apply intFinSum_congr N
      intro x _
      cases Bout x <;> simp [indInt]
    rw [hL, hR1] at h1
    exact h1
  -- Step 2: `∑_{x < N} CA(x)^2 <= |Bh| * P_{B'}(A)`.
  have hCA2_le : intFinSum (fun x => CA x * CA x) N <= setCardZ N Bh * pairCountZ N A B' := by
    have hexp : intFinSum (fun x => CA x * CA x) N =
        intFinSum (fun z1 => intFinSum (fun z2 => intFinSum (fun x =>
          if Bh z1 && Bh z2 && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * z2)) then 1 else 0) N) N) N := by
      have hx : ∀ x, x < N → CA x * CA x = intFinSum (fun z1 => intFinSum (fun z2 =>
          if Bh z1 && Bh z2 && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * z2)) then 1 else 0) N) N := by
        intro x _
        unfold CA
        rw [← intFinSum_mul_right]
        apply intFinSum_congr N
        intro z1 _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr N
        intro z2 _
        cases Bh z1 <;> cases Bh z2 <;> cases A (zAdd N x (2 * z1)) <;> cases A (zAdd N x (2 * z2)) <;> simp
      rw [intFinSum_congr N hx, intFinSum_swap]
      apply intFinSum_congr N
      intro z1 _
      exact intFinSum_swap _ N N
    rw [hexp]
    unfold setCardZ
    rw [← intFinSum_mul_right (pairCountZ N A B')]
    apply intFinSum_mono N
    intro z1 _
    cases hBh1 : Bh z1
    · simp [indInt, intFinSum_zero]
    · simp only [Bool.true_and, indInt, ite_true, Int.one_mul]
      -- For fixed `z1 ∈ Bh`, shift `z2 = zAdd N z1 y` (`y = zSub N z2 z1`):
      have hz2_sh :
          intFinSum (fun z2 => intFinSum (fun x => if Bh z2 && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * z2)) then (1 : Int) else 0) N) N =
          intFinSum (fun y => intFinSum (fun x => if Bh (zAdd N z1 y) && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * zAdd N z1 y)) then (1 : Int) else 0) N) N := by
        have h1 := intFinSum_mod_add_eq N hN (fun z2 => intFinSum (fun x => if Bh z2 && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * z2)) then (1 : Int) else 0) N) z1
        rw [← h1]
        apply intFinSum_congr N
        intro y _
        unfold zAdd
        rw [Nat.add_comm y z1]
      rw [hz2_sh]
      unfold pairCountZ midRepZ
      conv => rhs; rw [intFinSum_swap]
      apply intFinSum_mono N
      intro y hy
      -- Shift `u = x + 2*z1 + y` so `x + 2*z1 = u - y` and `x + 2*(z1 + y) = u + y`:
      have hx_sh :
          intFinSum (fun x => if Bh (zAdd N z1 y) && A (zAdd N x (2 * z1)) && A (zAdd N x (2 * zAdd N z1 y)) then (1 : Int) else 0) N =
          intFinSum (fun u => if Bh (zAdd N z1 y) && A (zSub N u y) && A (zAdd N u y) then (1 : Int) else 0) N := by
        have h1 := intFinSum_mod_add_eq N hN (fun u => if Bh (zAdd N z1 y) && A (zSub N u y) && A (zAdd N u y) then (1 : Int) else 0) (2 * z1 + y)
        rw [← h1]
        apply intFinSum_congr N
        intro x _
        have e1 : zSub N ((x + (2 * z1 + y)) % N) y = zAdd N x (2 * z1) := by
          unfold zSub zAdd
          have hy_lt := Nat.mod_lt y hN
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have he : x + (2 * z1 + y) + (N - y % N) = (x + 2 * z1) + (y / N + 1) * N := by
            have := Nat.div_add_mod y N
            grind
          rw [he, Nat.add_mul_mod_self_right]
        have e2 : zAdd N ((x + (2 * z1 + y)) % N) y = zAdd N x (2 * zAdd N z1 y) := by
          unfold zAdd
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod x (2 * _), Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod 2, ← Nat.add_mod]
          congr 1
          grind
        rw [e1, e2]
      rw [hx_sh]
      apply intFinSum_mono N
      intro u _
      cases hBh2 : Bh (zAdd N z1 y)
      · cases B' y <;> cases A (zSub N u y) <;> cases A (zAdd N u y) <;> simp
      · have hy_mem : B' y = true := by
          have hy_eq : y = zSub N (zAdd N z1 y) z1 := by
            have h1 : zAdd N z1 y = zAdd N y z1 := by
              unfold zAdd
              rw [Nat.add_comm]
            rw [h1]
            exact (zSub_zAdd_cancel N y z1 hN hy).symm
          rw [hy_eq]
          exact bohrMem_mono N d gam (rho_h + rho_h) rho' _ h2h
            (bohrMem_sub N d gam rho_h rho_h _ _ hN hBh2 hBh1)
        cases A (zSub N u y) <;> cases A (zAdd N u y) <;> simp [hy_mem]
  -- Combine Step 1 and Step 2, then cancel `|Bh| > 0` (`0 ∈ Bh`):
  have hBh_pos : 0 < setCardZ N Bh := by
    have hpt : ∀ x, x < N → (if x = 0 then (1 : Int) else 0) <= indInt (Bh x) := by
      intro x _
      by_cases hx0 : x = 0
      · subst hx0
        simp [Bh, bohrMem_zero, indInt]
      · cases Bh x <;> simp [hx0, indInt]
    have hs := intFinSum_mono N hpt
    rw [intFinSum_indicator (fun _ => 1) 0 N hN] at hs
    unfold setCardZ
    omega
  have hBout_nn : 0 <= setCardZ N Bout :=
    intFinSum_nonneg N (fun x _ => by cases Bout x <;> simp [indInt])
  have hcomb := Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_left hCA2_le hBout_nn)
  have hl : (setCardZ N A * setCardZ N Bh) * (setCardZ N A * setCardZ N Bh) =
            setCardZ N Bh * (setCardZ N A * setCardZ N A * setCardZ N Bh) := by grind
  have hr : setCardZ N Bout * (setCardZ N Bh * pairCountZ N A B') =
            setCardZ N Bh * (setCardZ N Bout * pairCountZ N A B') := by grind
  rw [hl, hr] at hcomb
  by_cases hle : setCardZ N A * setCardZ N A * setCardZ N Bh <= setCardZ N Bout * pairCountZ N A B'
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : setCardZ N Bout * pairCountZ N A B' < setCardZ N A * setCardZ N A * setCardZ N Bh)
      hBh_pos
    omega

/-! ### Part 3: Exact Physical-Space Kelley-Meka Variance Amplification & 3-AP-Free Corollary -/

/-- **MAIN THEOREM 2 (EXACT PHYSICAL-SPACE KELLEY-MEKA VARIANCE AMPLIFICATION ON BOHR SETS)**:
    For EVERY `N > 0`, EVERY `A ⊆ B = B(Γ, ρ)` with `ρ + ρ' <= ρ_out`:
      `|A| * (|B_out| - |A|) * (|B_out| * E_{B'}(A) - P_{B'}(A)^2)
         >= (|A| * P_{B'}(A) - |B_out| * T_{3, B'}(A))^2`. -/
theorem bohr_3ap_variance_amplification (N d : Nat) (gam : Nat → Nat) (rho rho' rho_out : Nat)
    (hN : 0 < N) (hhi : rho + rho' <= rho_out) (A : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true) :
    let B'   := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    let a := setCardZ N A
    let b := setCardZ N Bout
    let P := pairCountZ N A B'
    let T := ap3CountZ N A B'
    let E := restEnergyZ N A B'
    (a * P - b * T) * (a * P - b * T) <= a * (b - a) * (b * E - P * P) := by
  dsimp only
  let B'   := bohrMem N d gam rho'
  let Bout := bohrMem N d gam rho_out
  let R    := midRepZ N A B'
  let a := setCardZ N A
  let b := setCardZ N Bout
  let P := pairCountZ N A B'
  let T := ap3CountZ N A B'
  let E := restEnergyZ N A B'
  -- Support of `R` is contained in `Bout`: if `Bout u = false`, then `R u = 0`.
  have hR_supp : ∀ u, u < N → Bout u = false → R u = 0 := by
    intro u hu hnot
    unfold R midRepZ
    calc intFinSum (fun y => if (B' y && A (zSub N u y) && A (zAdd N u y)) = true then (1 : Int) else 0) N
        = intFinSum (fun _ => (0 : Int)) N := intFinSum_congr N (fun y _ => by
            cases hB' : B' y
            · simp
            · cases hA1 : A (zSub N u y)
              · simp
              · exfalso
                have hB1 := hsub _ (zSub_lt N _ _ hN) hA1
                have hbu : Bout u = true := by
                  rw [← zAdd_zSub_cancel N u y hN hu]
                  exact bohrMem_mono N d gam (rho + rho') rho_out _ hhi
                    (bohrMem_add N d gam rho rho' _ _ hN hB1 hB')
                rw [hbu] at hnot
                contradiction)
      _ = 0 := intFinSum_zero N
  have hA_sub_Bout : ∀ u, u < N → A u = true → Bout u = true :=
    fun u hu hA => bohrMem_mono N d gam rho rho_out u (by omega) (hsub u hu hA)
  -- Split `E = E_in + E_out` on `A` and `Bout \ A`:
  let Ein  := intFinSum (fun u => if A u then R u * R u else 0) N
  let Eout := intFinSum (fun u => if Bout u && !A u then R u * R u else 0) N
  have hE_split : E = Ein + Eout := by
    unfold E restEnergyZ Ein Eout
    rw [← intFinSum_add]
    apply intFinSum_congr N
    intro u hu
    change R u * R u = (if A u = true then R u * R u else 0) + (if (Bout u && !A u) = true then R u * R u else 0)
    cases hAu : A u
    · cases hBu : Bout u
      · simp [hR_supp u hu hBu]
      · simp
    · simp
  -- CS on `A`: `T^2 <= a * Ein`:
  have hcs_in : T * T <= a * Ein := by
    have h1 := int_cs_1d (fun u => indInt (A u)) (fun u => if A u then R u else 0) N
    have hL : intFinSum (fun u => indInt (A u) * (if A u then R u else 0)) N = T := by
      unfold T ap3CountZ
      apply intFinSum_congr N
      intro u _
      change indInt (A u) * (if A u = true then R u else 0) = if A u = true then R u else 0
      cases A u <;> simp [indInt]
    have hR1 : intFinSum (fun u => indInt (A u) * indInt (A u)) N = a := by
      unfold a setCardZ
      apply intFinSum_congr N
      intro u _
      cases A u <;> simp [indInt]
    have hR2 : intFinSum (fun u => (if A u then R u else 0) * (if A u then R u else 0)) N = Ein := by
      unfold Ein
      apply intFinSum_congr N
      intro u _
      cases A u <;> simp
    rw [hL, hR1, hR2] at h1
    exact h1
  -- CS on `Bout \ A`: `(P - T)^2 <= (b - a) * Eout`:
  have hcs_out : (P - T) * (P - T) <= (b - a) * Eout := by
    have h1 := int_cs_1d (fun u => indInt (Bout u && !A u)) (fun u => if Bout u && !A u then R u else 0) N
    have hL : intFinSum (fun u => indInt (Bout u && !A u) * (if Bout u && !A u then R u else 0)) N = P - T := by
      unfold P pairCountZ T ap3CountZ
      rw [← intFinSum_sub]
      apply intFinSum_congr N
      intro u hu
      change indInt (Bout u && !A u) * (if (Bout u && !A u) = true then R u else 0) =
             R u - (if A u = true then R u else 0)
      cases hAu : A u
      · cases hBu : Bout u
        · simp [indInt, hR_supp u hu hBu]
        · simp [indInt]
      · simp [indInt]
    have hR1 : intFinSum (fun u => indInt (Bout u && !A u) * indInt (Bout u && !A u)) N = b - a := by
      unfold b a setCardZ
      rw [← intFinSum_sub]
      apply intFinSum_congr N
      intro u hu
      cases hAu : A u
      · cases Bout u <;> simp [indInt]
      · simp [hA_sub_Bout u hu hAu, indInt]
    have hR2 : intFinSum (fun u => (if Bout u && !A u then R u else 0) * (if Bout u && !A u then R u else 0)) N = Eout := by
      unfold Eout
      apply intFinSum_congr N
      intro u _
      cases (Bout u && !A u) <;> simp
    rw [hL, hR1, hR2] at h1
    exact h1
  have ha_nn : 0 <= a := intFinSum_nonneg N (fun x _ => by cases A x <;> simp [indInt])
  have hba_nn : 0 <= b - a := by
    unfold b a setCardZ
    rw [← intFinSum_sub]
    apply intFinSum_nonneg N
    intro u hu
    cases hAu : A u
    · cases Bout u <;> simp [indInt]
    · simp [hA_sub_Bout u hu hAu, indInt]
  have hb_nn : 0 <= b := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left hcs_in (Int.mul_nonneg hb_nn hba_nn)
  have m2 := Int.mul_le_mul_of_nonneg_left hcs_out (Int.mul_nonneg hb_nn ha_nn)
  -- Exact identity: `b*(b - a)*T^2 + b*a*(P - T)^2 - a*(b - a)*P^2 = (a*P - b*T)^2`.
  have hid : (b * (b - a)) * (T * T) + (b * a) * ((P - T) * (P - T)) - a * (b - a) * (P * P) =
             (a * P - b * T) * (a * P - b * T) := by grind
  have hsum : (b * (b - a)) * (a * Ein) + (b * a) * ((b - a) * Eout) = a * (b - a) * (b * E) := by
    rw [hE_split]
    grind
  grind

def Is3APFreeZ (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ u y, u < N → y < N → A (zSub N u y) = true → A u = true → A (zAdd N u y) = true → y = 0

/-- **MAIN THEOREM 3 (EXACT 3-AP-FREE BOHR RESTRICTED-ENERGY EXCESS ON `Z/NZ`)**:
    Whenever `A ⊆ B` is 3-AP-free on `Z/NZ` (`T_{3, B'}(A) = |A|`):
      `|A|^2 * (P_{B'}(A) - |B_out|)^2 <= |A| * (|B_out| - |A|) * (|B_out| * E_{B'}(A) - P_{B'}(A)^2)`. -/
theorem bohr_3ap_free_energy_excess (N d : Nat) (gam : Nat → Nat) (rho rho' rho_out : Nat)
    (hN : 0 < N) (hhi : rho + rho' <= rho_out) (A : Nat → Bool)
    (hsub : ∀ x, x < N → A x = true → bohrMem N d gam rho x = true)
    (hfree : Is3APFreeZ N A) :
    let B'   := bohrMem N d gam rho'
    let Bout := bohrMem N d gam rho_out
    let a := setCardZ N A
    let b := setCardZ N Bout
    let P := pairCountZ N A B'
    let E := restEnergyZ N A B'
    (a * a) * ((P - b) * (P - b)) <= a * (b - a) * (b * E - P * P) := by
  dsimp only
  let B' := bohrMem N d gam rho'
  have hT_eq : ap3CountZ N A B' = setCardZ N A := by
    unfold ap3CountZ setCardZ
    apply intFinSum_congr N
    intro u hu
    cases hAu : A u
    · simp [indInt]
    · simp only [ite_true, indInt]
      unfold midRepZ
      have hy_e : ∀ y, y < N →
          (if B' y && A (zSub N u y) && A (zAdd N u y) then (1 : Int) else 0) = if y = 0 then 1 else 0 := by
        intro y hy
        by_cases hy0 : y = 0
        · subst hy0
          have hs0 : zSub N u 0 = u := by
            unfold zSub
            simp [Nat.mod_eq_of_lt hu]
          have ha0 : zAdd N u 0 = u := by
            unfold zAdd
            simp [Nat.mod_eq_of_lt hu]
          simp [B', bohrMem_zero, hs0, ha0, hAu]
        · simp only [hy0, ite_false]
          cases hB' : B' y
          · simp
          · cases hA1 : A (zSub N u y)
            · simp
            · cases hA2 : A (zAdd N u y)
              · simp
              · exact absurd (hfree u y hu hy hA1 hAu hA2) hy0
      rw [intFinSum_congr N hy_e, intFinSum_indicator (fun _ => 1) 0 N hN]
  have hv := bohr_3ap_variance_amplification N d gam rho rho' rho_out hN hhi A hsub
  dsimp only at hv
  rw [hT_eq] at hv
  have hre : (setCardZ N A * pairCountZ N A B' - setCardZ N (bohrMem N d gam rho_out) * setCardZ N A) *
             (setCardZ N A * pairCountZ N A B' - setCardZ N (bohrMem N d gam rho_out) * setCardZ N A) =
             (setCardZ N A * setCardZ N A) * ((pairCountZ N A B' - setCardZ N (bohrMem N d gam rho_out)) *
                                              (pairCountZ N A B' - setCardZ N (bohrMem N d gam rho_out))) := by grind
  rw [hre] at hv
  exact hv

/-! ### Part 4: Concrete Non-Vacuity Witnesses on `Z / 11 Z` -/

/-- Witness 3-AP-free subset `{1, 2, 9, 10} ⊆ Z / 11 Z`. -/
def witnessA11 (x : Nat) : Bool :=
  x == 1 || x == 2 || x == 9 || x == 10

private theorem witnessA11_3ap_free : Is3APFreeZ 11 witnessA11 := by
  intro u y hu hy h1 h2 h3
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by omega
  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [witnessA11, zSub, zAdd]

/-- Concrete non-vacuity witness showing all hypotheses of `bohr_pair_count_lower_bound`,
    `bohr_3ap_variance_amplification`, and `bohr_3ap_free_energy_excess` are jointly
    satisfiable on a nontrivial rank-1 Bohr hierarchy in `Z / 11 Z`. -/
theorem nonvacuity_bohr_roth_bridge :
    ∃ (N d : Nat) (gam : Nat → Nat) (rho rho_h rho' rho_out : Nat) (A : Nat → Bool),
      N % 2 = 1 ∧
      rho_h + rho_h <= rho' ∧
      rho + rho' <= rho_out ∧
      (∀ x, x < N → A x = true → bohrMem N d gam rho x = true) ∧
      Is3APFreeZ N A ∧
      setCardZ N A = 4 ∧
      setCardZ N (bohrMem N d gam rho_h) = 3 ∧
      setCardZ N (bohrMem N d gam rho') = 5 ∧
      setCardZ N (bohrMem N d gam rho_out) = 9 ∧
      pairCountZ N A (bohrMem N d gam rho') = 8 ∧
      ap3CountZ N A (bohrMem N d gam rho') = 4 ∧
      restEnergyZ N A (bohrMem N d gam rho') = 20 := by
  refine ⟨11, 1, (fun _ => 1), 2, 1, 2, 4, witnessA11, rfl, by omega, by omega, ?_, witnessA11_3ap_free, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hAx
    have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [witnessA11, bohrMem, circDist]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Concrete non-vacuity witness showing `bohr_3ap_free_energy_excess` also admits a
    strictly positive excess regime (`P_{B'}(A) > |B_out|`) on `Z / 11 Z` with `|A| = 4`,
    `|B_out| = 11`, `P = 16`, `T = 4`, `E = 36`. -/
theorem nonvacuity_3ap_free_positive_excess :
    ∃ (N d : Nat) (gam : Nat → Nat) (rho rho' rho_out : Nat) (A : Nat → Bool),
      0 < N ∧
      rho + rho' <= rho_out ∧
      (∀ x, x < N → A x = true → bohrMem N d gam rho x = true) ∧
      Is3APFreeZ N A ∧
      setCardZ N A = 4 ∧
      setCardZ N (bohrMem N d gam rho_out) = 11 ∧
      pairCountZ N A (bohrMem N d gam rho') = 16 ∧
      setCardZ N (bohrMem N d gam rho_out) < pairCountZ N A (bohrMem N d gam rho') ∧
      restEnergyZ N A (bohrMem N d gam rho') = 36 := by
  refine ⟨11, 0, (fun _ => 0), 0, 0, 0, witnessA11, by omega, by omega, ?_, witnessA11_3ap_free, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ _
    rfl
  · decide
  · decide
  · decide
  · decide
  · decide

end Erdos142.Z3APBohrRoth
