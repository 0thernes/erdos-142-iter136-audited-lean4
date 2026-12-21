set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M101 — All-Dimension Flat Positive-Dual Disproof on `F_5^n` & Two-Branch Balanced-Dual `L^{2^m}` Dichotomy

- **Original atlas filename:** `M03_FlatDualDisproof_TwoBranch_LpCore.lean`
- **Namespace:** `Erdos142.M03FlatDualTwoBranch`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `D_Refutation`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves a
sublinear asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to tactic/syntax and preamble drift (single-line `;` chaining
after `by omega` / `by simp`, the `Int.le_total 1 S` split inside `int_cs_1d` where
`S = 1` falls into the `S <= 1` branch, `unfold` expanding both sides of `f5Add_split`
and `in012_split`, un-beta-reduced `let`-bindings blocking `rw`, and `Nat.mul_comm` /
`Int.mul_assoc` rewrite targeting). Zero mathematical defects were found in any of the
25 original theorem statements. All 25 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by 6 supplementary
theorems establishing direct `Prop`-level 4-AP-freeness of `{0, 1, 2}^n ⊆ F_5^n`
(`in012_4ap_free_all_n`), exact all-moment flatness and zero centered moments for all
`n` and `p` (`m03_flat_positive_dual_all_lp_flat`), `Nat`-to-`Int` finite-sum casting
(`natFinSum_cast_eq_intFinSum`), the exact exponential threshold `2 * 25^n < 27^n` for
`n >= 10` (`two_mul_pow25_lt_pow27`), full all-`n >= 10` instantiation of the
two-branch dichotomy into Branch 1 by `{0, 1, 2}^n`
(`m03_flat_dual_satisfies_dichotomy_branch1`), and non-vacuity of Branch 2 with
strictly positive lower bound (`nonvacuity_two_branch_branch2`).

**Exact formal boundary:** This module machine-checks (1) the exact all-`m >= 1`
integer `2^m`-Hölder inequality on arbitrary finite subsets `A ⊆ {0, ..., N - 1}`
(`int_holder_pow2_subset`); (2) the all-dimension `F_5^n` counterexample
`A_n = {0, 1, 2}^n` (`m03_flat_positive_dual_disproof_all_n`, `in012_4ap_free_all_n`,
`m03_flat_positive_dual_all_lp_flat`), proving `|A_n| = 3^n`, zero nontrivial 4-APs
(`T4 = 3^n`), identically flat positive 4-AP dual `posDual4_f5 n (in012 n) x = 1`
for every `x < 5^n` (zero variance and zero `L^p` excess for every `p`), and exact
3-AP deficiency `T3 = 5^n`, completely refuting naive positive-dual `L^p` sifting for
4-AP-free sets on `F_5^n`; and (3) the elementary two-branch balanced-dual `L^{2^m}`
dichotomy (`m03_two_branch_4ap_balanced_dual_dichotomy`) splitting `T4 = |A|` and
`2 * N^2 <= |A|^3` into either 3-AP deficiency (`2 * N * T3 < |A|^3`) or a balanced-dual
`L^{2^m}` lower bound for `S_bal(x) = |A| * D3(x) - N * D4(x)`. It does not formalize
subsequent Kelley-Meka/Croot-Sisask almost-periodicity, Gowers `U^3` inverse theory,
or density-increment iteration on `F_5^n`.
-/

namespace Erdos142.M03FlatDualTwoBranch

/-! ### Part 1: Finite Sums over `Nat` & `Int` + Exact All-`m` Integer `2^m`-Hölder -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

theorem natFinSum_base5_split (f : Nat → Nat) :
    ∀ m, natFinSum f (5 * m) = natFinSum (fun r => natFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [natFinSum]
  | m + 1 => by
    have hsplit : ∀ k, natFinSum f (5 * m + k) = natFinSum f (5 * m) + natFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [natFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hsplit 5, natFinSum_base5_split f m, ← natFinSum_add]
    apply natFinSum_congr 5
    intro r _
    simp [natFinSum]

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
    rw [intFinSum_mul_left c f k, Int.mul_add]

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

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
      have hpt : ∀ i, i < m →
          (t * a i + s * b i) * (t * a i + s * b i) =
          (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i) := by
        intro i _
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : t * a i * (t * a i) = (t * t) * (a i * a i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a i) t (a i), ← Int.mul_assoc]
        have h2 : s * b i * (s * b i) = (s * s) * (b i * b i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b i) s (b i), ← Int.mul_assoc]
        have h3 : t * a i * (s * b i) = (t * s) * (a i * b i) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a i) s (b i), ← Int.mul_assoc]
        have h4 : s * b i * (t * a i) = (t * s) * (a i * b i) := by
          rw [Int.mul_comm (s * b i) (t * a i), h3]
        rw [h1, h2, h3, h4, Int.mul_assoc 2 (t * s) (a i * b i)]
        omega
      rw [intFinSum_congr m hpt,
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  if hB0 : B = 0 then
    have h1 := hq 1 (-(A + 1) * S)
    have h1' : 0 <= 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S := by
      simp only [hB0, Int.mul_zero, Int.add_zero] at h1
      exact h1
    have hS0 : S = 0 := by
      if hnz : S = 0 then
        exact hnz
      else
        have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by
          rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul,
              Int.mul_assoc, Int.mul_assoc]
          omega
        rw [hre] at h1'
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  else
    have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by
      have h1' : (B * B) * A = B * (A * B) := by
        rw [Int.mul_assoc, Int.mul_comm B A]
      have h2' : 2 * (B * (-S)) * S = -(2 * (B * (S * S))) := by
        rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
      have h3' : ((-S) * (-S)) * B = B * (S * S) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
      rw [h1', h2', h3', Int.mul_sub]
      omega
    rw [hid] at h1
    if hle : S * S <= A * B then
      exact hle
    else
      exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

theorem intPow_mul (x y : Int) : ∀ k, intPow (x * y) k = intPow x k * intPow y k
  | 0 => by simp [intPow]
  | k + 1 => by
    simp only [intPow, intPow_mul x y k]
    rw [Int.mul_assoc, Int.mul_left_comm (intPow y k) x y, ← Int.mul_assoc]

theorem intPow_add (x : Int) : ∀ a b, intPow x (a + b) = intPow x a * intPow x b
  | a, 0 => by simp [intPow]
  | a, b + 1 => by
    rw [Nat.add_succ]
    simp only [intPow, intPow_add x a b]
    rw [Int.mul_assoc]

theorem intPow_nonneg_of_nonneg (x : Int) (hx : 0 <= x) : ∀ k, 0 <= intPow x k
  | 0 => by simp [intPow]
  | k + 1 => Int.mul_nonneg (intPow_nonneg_of_nonneg x hx k) hx

theorem intPow_even_nonneg (x : Int) : ∀ k, 0 <= intPow x (2 * k)
  | 0 => by simp [intPow]
  | k + 1 => by
    have he : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [he, intPow_add]
    have h2 : intPow x 2 = x * x := by simp [intPow]
    rw [h2]
    exact Int.mul_nonneg (intPow_even_nonneg x k) (int_sq_nonneg x)

theorem intPow_mono_nonneg (a b : Int) (ha : 0 <= a) (hab : a <= b) :
    ∀ k, intPow a k <= intPow b k
  | 0 => Int.le_refl 1
  | k + 1 => by
    simp only [intPow]
    exact Int.mul_le_mul (intPow_mono_nonneg a b ha hab k) hab ha (intPow_nonneg_of_nonneg b (by omega) k)

/-- **THEOREM 2 (EXACT ALL-`m` INTEGER `2^m`-HÖLDER INEQUALITY ON ANY SUBSET `A`)**:
    For EVERY `N : Nat`, EVERY `A : Nat → Bool`, EVERY `S : Nat → Int`, and EVERY `m >= 1`:
      `intPow (∑_{x ∈ A} S x) (2^m) <= intPow |A| (2^m - 1) * ∑_{x < N} intPow (S x) (2^m)`! -/
theorem int_holder_pow2_subset (N : Nat) (A : Nat → Bool) (S : Nat → Int) :
    ∀ m, 1 <= m →
      intPow (intFinSum (fun x => if A x then S x else 0) N) (2 ^ m) <=
      intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 ^ m - 1) *
      intFinSum (fun x => intPow (S x) (2 ^ m)) N
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp only [Nat.pow_one]
    have hcs := int_cs_1d (fun x => if A x then (1 : Int) else 0) (fun x => if A x then S x else 0) N
    have hL : intFinSum (fun x => (if A x then (1 : Int) else 0) * (if A x then S x else 0)) N =
              intFinSum (fun x => if A x then S x else 0) N := by
      apply intFinSum_congr N
      intro x _
      cases A x <;> simp
    have hA : intFinSum (fun x => (if A x then (1 : Int) else 0) * (if A x then (1 : Int) else 0)) N =
              intFinSum (fun x => if A x then (1 : Int) else 0) N := by
      apply intFinSum_congr N
      intro x _
      cases A x <;> simp
    have hS : intFinSum (fun x => (if A x then S x else 0) * (if A x then S x else 0)) N <=
              intFinSum (fun x => intPow (S x) 2) N := by
      apply intFinSum_mono N
      intro x _
      cases A x
      · simp [intPow, int_sq_nonneg]
      · simp [intPow]
    rw [hL, hA] at hcs
    have ha_nn : 0 <= intFinSum (fun x => if A x then (1 : Int) else 0) N :=
      intFinSum_nonneg N (fun x _ => by cases A x <;> simp)
    have hstep := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hS ha_nn)
    have hL2 : intPow (intFinSum (fun x => if A x then S x else 0) N) 2 =
               intFinSum (fun x => if A x then S x else 0) N *
               intFinSum (fun x => if A x then S x else 0) N := by
      simp [intPow]
    have hA1 : intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 - 1) =
               intFinSum (fun x => if A x then (1 : Int) else 0) N := by
      simp [intPow]
    rw [hL2, hA1]
    exact hstep
  | m + 2, _ => by
    have hsub_all : ∀ k, 1 <= k →
        intPow (intFinSum (fun x => if A x then S x else 0) N) (2 ^ k) <=
        intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 ^ k - 1) *
        intFinSum (fun x => if A x then intPow (S x) (2 ^ k) else 0) N := by
      intro k
      induction k with
      | zero =>
        intro h
        omega
      | succ r ih =>
        intro _
        cases r with
        | zero =>
          have hcs := int_cs_1d (fun x => if A x then (1 : Int) else 0) (fun x => if A x then S x else 0) N
          have hL : intFinSum (fun x => (if A x then (1 : Int) else 0) * (if A x then S x else 0)) N =
                    intFinSum (fun x => if A x then S x else 0) N := by
            apply intFinSum_congr N
            intro x _
            cases A x <;> simp
          have hA : intFinSum (fun x => (if A x then (1 : Int) else 0) * (if A x then (1 : Int) else 0)) N =
                    intFinSum (fun x => if A x then (1 : Int) else 0) N := by
            apply intFinSum_congr N
            intro x _
            cases A x <;> simp
          have hS : intFinSum (fun x => (if A x then S x else 0) * (if A x then S x else 0)) N =
                    intFinSum (fun x => if A x then intPow (S x) 2 else 0) N := by
            apply intFinSum_congr N
            intro x _
            cases A x <;> simp [intPow]
          rw [hL, hA, hS] at hcs
          have hL2 : intPow (intFinSum (fun x => if A x then S x else 0) N) (2 ^ 1) =
                     intFinSum (fun x => if A x then S x else 0) N *
                     intFinSum (fun x => if A x then S x else 0) N := by
            simp [intPow]
          have hA1 : intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 ^ 1 - 1) =
                     intFinSum (fun x => if A x then (1 : Int) else 0) N := by
            simp [intPow]
          change intPow (intFinSum (fun x => if A x then S x else 0) N) (2 ^ 1) <=
                 intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 ^ 1 - 1) *
                 intFinSum (fun x => if A x then intPow (S x) 2 else 0) N
          rw [hL2, hA1]
          exact hcs
        | succ q =>
          have ih' := ih (by omega)
          let cA := intFinSum (fun x => if A x then (1 : Int) else 0) N
          let sumS := intFinSum (fun x => if A x then S x else 0) N
          let sumSq := intFinSum (fun x => if A x then intPow (S x) (2 ^ (q + 1)) else 0) N
          have hL_nn : 0 <= intPow sumS (2 ^ (q + 1)) := by
            have he : 2 ^ (q + 1) = 2 * 2 ^ q := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [he]
            exact intPow_even_nonneg sumS (2 ^ q)
          have hsq := Int.mul_le_mul ih' ih' hL_nn (Int.le_trans hL_nn ih')
          have hcs2 := int_cs_1d
            (fun x => if A x then (1 : Int) else 0)
            (fun x => if A x then intPow (S x) (2 ^ (q + 1)) else 0) N
          have h1 : intFinSum (fun x => (if A x then (1 : Int) else 0) *
                      (if A x then intPow (S x) (2 ^ (q + 1)) else 0)) N = sumSq := by
            apply intFinSum_congr N
            intro x _
            cases A x <;> simp
          have h2 : intFinSum (fun x => (if A x then (1 : Int) else 0) *
                      (if A x then (1 : Int) else 0)) N = cA := by
            apply intFinSum_congr N
            intro x _
            cases A x <;> simp
          have hexp : 2 ^ (q + 1) + 2 ^ (q + 1) = 2 ^ (q + 2) := by
            rw [Nat.pow_succ 2 (q + 1)]
            omega
          have h3 : intFinSum (fun x =>
                      (if A x then intPow (S x) (2 ^ (q + 1)) else 0) *
                      (if A x then intPow (S x) (2 ^ (q + 1)) else 0)) N =
                    intFinSum (fun x => if A x then intPow (S x) (2 ^ (q + 2)) else 0) N := by
            apply intFinSum_congr N
            intro x _
            cases A x
            · simp
            · simp only [ite_true]
              rw [← intPow_add, hexp]
          rw [h1, h2, h3] at hcs2
          have hmul_c := Int.mul_le_mul_of_nonneg_left hcs2 (int_sq_nonneg (intPow cA (2 ^ (q + 1) - 1)))
          have hL_eq : intPow sumS (2 ^ (q + 1)) * intPow sumS (2 ^ (q + 1)) = intPow sumS (2 ^ (q + 2)) := by
            rw [← intPow_add, hexp]
          have hR_eq :
              (intPow cA (2 ^ (q + 1) - 1) * intPow cA (2 ^ (q + 1) - 1)) *
                (cA * intFinSum (fun x => if A x then intPow (S x) (2 ^ (q + 2)) else 0) N) =
              intPow cA (2 ^ (q + 2) - 1) *
                intFinSum (fun x => if A x then intPow (S x) (2 ^ (q + 2)) else 0) N := by
            have hc1 : intPow cA (2 ^ (q + 1) - 1) * intPow cA (2 ^ (q + 1) - 1) * cA =
                       intPow cA (2 ^ (q + 2) - 1) := by
              rw [← intPow_add]
              have h1' : intPow cA (2 ^ (q + 1) - 1 + (2 ^ (q + 1) - 1)) * cA =
                         intPow cA ((2 ^ (q + 1) - 1 + (2 ^ (q + 1) - 1)) + 1) := rfl
              rw [h1']
              congr 1
              have hp : 1 <= 2 ^ (q + 1) := Nat.pow_pos (by omega)
              rw [Nat.pow_succ 2 (q + 1)]
              omega
            rw [← Int.mul_assoc, hc1]
          have hmid_eq :
              (intPow cA (2 ^ (q + 1) - 1) * sumSq) * (intPow cA (2 ^ (q + 1) - 1) * sumSq) =
              (intPow cA (2 ^ (q + 1) - 1) * intPow cA (2 ^ (q + 1) - 1)) * (sumSq * sumSq) := by
            rw [Int.mul_assoc, Int.mul_left_comm sumSq (intPow cA (2 ^ (q + 1) - 1)) sumSq, ← Int.mul_assoc]
          change intPow sumS (2 ^ (q + 1)) * intPow sumS (2 ^ (q + 1)) <=
                 (intPow cA (2 ^ (q + 1) - 1) * sumSq) * (intPow cA (2 ^ (q + 1) - 1) * sumSq) at hsq
          rw [hL_eq, hmid_eq] at hsq
          rw [hR_eq] at hmul_c
          exact Int.le_trans hsq hmul_c
    have hsub := hsub_all (m + 2) (by omega)
    have hdom :
        intFinSum (fun x => if A x then intPow (S x) (2 ^ (m + 2)) else 0) N <=
        intFinSum (fun x => intPow (S x) (2 ^ (m + 2))) N := by
      apply intFinSum_mono N
      intro x _
      cases A x
      · simp only [Bool.false_eq_true, ite_false]
        have he : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [he]
        exact intPow_even_nonneg (S x) (2 ^ (m + 1))
      · exact Int.le_refl _
    have hcA_nn : 0 <= intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) (2 ^ (m + 2) - 1) :=
      intPow_nonneg_of_nonneg _ (intFinSum_nonneg N (fun x _ => by cases A x <;> simp)) _
    exact Int.le_trans hsub (Int.mul_le_mul_of_nonneg_left hdom hcA_nn)

/-! ### Part 2: All-`n` Disproof of Naive Positive-Dual `L^p` Sifting on `F_5^n` (`A_n = {0, 1, 2}^n`) -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def in012 : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | n + 1, x => decide (x % 5 < 3) && in012 n (x / 5)

def posDual4_f5 (n : Nat) (A : Nat → Bool) (x : Nat) : Nat :=
  natFinSum (fun d =>
    let x1 := f5Add n x d
    let x2 := f5Add n x1 d
    let x3 := f5Add n x2 d
    if A x1 && A x2 && A x3 then 1 else 0) (5 ^ n)

def posDual3_f5 (n : Nat) (A : Nat → Bool) (x : Nat) : Nat :=
  natFinSum (fun d =>
    let x1 := f5Add n x d
    let x2 := f5Add n x1 d
    if A x1 && A x2 then 1 else 0) (5 ^ n)

def cardF5 (n : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then 1 else 0) (5 ^ n)

def T3_f5 (n : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then posDual3_f5 n A x else 0) (5 ^ n)

def T4_f5 (n : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then posDual4_f5 n A x else 0) (5 ^ n)

theorem f5Add_split (n r1 r2 q1 q2 : Nat) (hr1 : r1 < 5) (hr2 : r2 < 5) :
    f5Add (n + 1) (r1 + 5 * q1) (r2 + 5 * q2) = (r1 + r2) % 5 + 5 * f5Add n q1 q2 := by
  simp only [f5Add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hr1, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr2, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hr2, Nat.zero_add]

theorem in012_split (n r q : Nat) (hr : r < 5) :
    in012 (n + 1) (r + 5 * q) = (decide (r < 3) && in012 n q) := by
  simp only [in012]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hr, Nat.zero_add]

/-- **THEOREM 1 (ALL-`n` DISPROOF OF NAIVE POSITIVE-DUAL `L^p` SIFTING FOR `M03` ON `F_5^n`)**:
    For EVERY dimension `n : Nat`, `A_n = {0, 1, 2}^n ⊆ F_5^n` satisfies:
      1. `cardF5 n (in012 n) = 3 ^ n`,
      2. **IDENTICALLY FLAT POSITIVE 4-AP DUAL**: `∀ x < 5^n, posDual4_f5 n (in012 n) x = 1`!
         (Zero variance, `‖D_A‖_{L^p} = E[D_A] = 1` for EVERY `p` — completely refuting naive positive-dual sifting!),
      3. `A_n` is **4-AP-FREE** (`T4_f5 n (in012 n) = 3 ^ n`, ONLY trivial `d = 0` 4-APs!),
      4. **EXACT 3-AP DEFICIENCY**: `T3_f5 n (in012 n) = 5 ^ n` (`(25 / 27)^n` exponential deficiency!). -/
theorem m03_flat_positive_dual_disproof_all_n :
    ∀ n,
      cardF5 n (in012 n) = 3 ^ n ∧
      (∀ x, x < 5 ^ n → posDual4_f5 n (in012 n) x = 1) ∧
      T4_f5 n (in012 n) = 3 ^ n ∧
      T3_f5 n (in012 n) = 5 ^ n
  | 0 => by
    refine ⟨by simp [cardF5, in012, natFinSum],
            fun x hx => by
              simp at hx
              subst hx
              simp [posDual4_f5, f5Add, in012, natFinSum],
            by simp [T4_f5, posDual4_f5, f5Add, in012, natFinSum],
            by simp [T3_f5, posDual3_f5, f5Add, in012, natFinSum]⟩
  | n + 1 => by
    have ⟨ih_card, ih_flat, _, ih_t3⟩ := m03_flat_positive_dual_disproof_all_n n
    have hcard : cardF5 (n + 1) (in012 (n + 1)) = 3 ^ (n + 1) := by
      unfold cardF5
      rw [Nat.pow_succ 5 n, Nat.mul_comm (5 ^ n) 5, natFinSum_base5_split]
      have h1 : ∀ r, r < 5 →
          natFinSum (fun q => if in012 (n + 1) (r + 5 * q) then 1 else 0) (5 ^ n) =
          if r < 3 then 3 ^ n else 0 := by
        intro r hr
        rw [natFinSum_congr (5 ^ n) (fun q _ => by rw [in012_split n r q hr])]
        by_cases h3 : r < 3
        · simp only [h3, decide_true, Bool.true_and, ite_true]
          exact ih_card
        · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
          exact natFinSum_zero (5 ^ n)
      rw [natFinSum_congr 5 h1]
      simp [natFinSum, Nat.pow_succ]
      omega
    have hflat : ∀ x, x < 5 ^ (n + 1) → posDual4_f5 (n + 1) (in012 (n + 1)) x = 1 := by
      intro x hx
      unfold posDual4_f5
      let rx := x % 5
      let qx := x / 5
      have hrx : rx < 5 := Nat.mod_lt x (by omega)
      have hqx : qx < 5 ^ n := by
        rw [Nat.pow_succ] at hx
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
      have hx_eq : x = rx + 5 * qx := by
        unfold rx qx
        omega
      rw [Nat.pow_succ 5 n, Nat.mul_comm (5 ^ n) 5, natFinSum_base5_split]
      have h1d : ∀ rx' : Fin 5,
          natFinSum (fun rd =>
            if ((rx'.val + rd) % 5 < 3) && ((rx'.val + 2 * rd) % 5 < 3) && ((rx'.val + 3 * rd) % 5 < 3)
            then 1 else 0) 5 = 1 := by
        decide
      have hr : ∀ rd, rd < 5 →
          natFinSum (fun qd =>
            let d := rd + 5 * qd
            let x1 := f5Add (n + 1) x d
            let x2 := f5Add (n + 1) x1 d
            let x3 := f5Add (n + 1) x2 d
            if in012 (n + 1) x1 && in012 (n + 1) x2 && in012 (n + 1) x3 then 1 else 0) (5 ^ n) =
          (if ((rx + rd) % 5 < 3) && ((rx + 2 * rd) % 5 < 3) && ((rx + 3 * rd) % 5 < 3) then 1 else 0) *
            posDual4_f5 n (in012 n) qx := by
        intro rd hrd
        unfold posDual4_f5
        rw [← natFinSum_mul_left]
        apply natFinSum_congr (5 ^ n)
        intro qd _
        dsimp only
        conv => lhs; rw [hx_eq]
        rw [f5Add_split n rx rd qx qd hrx hrd,
            f5Add_split n ((rx + rd) % 5) rd (f5Add n qx qd) qd (Nat.mod_lt _ (by omega)) hrd,
            f5Add_split n (((rx + rd) % 5 + rd) % 5) rd (f5Add n (f5Add n qx qd) qd) qd (Nat.mod_lt _ (by omega)) hrd,
            in012_split n ((rx + rd) % 5) _ (Nat.mod_lt _ (by omega)),
            in012_split n (((rx + rd) % 5 + rd) % 5) _ (Nat.mod_lt _ (by omega)),
            in012_split n ((((rx + rd) % 5 + rd) % 5 + rd) % 5) _ (Nat.mod_lt _ (by omega))]
        have e2 : ((rx + rd) % 5 + rd) % 5 = (rx + 2 * rd) % 5 := by omega
        have e3 : ((rx + 2 * rd) % 5 + rd) % 5 = (rx + 3 * rd) % 5 := by omega
        rw [e2, e3]
        by_cases c1 : (rx + rd) % 5 < 3 <;>
          by_cases c2 : (rx + 2 * rd) % 5 < 3 <;>
          by_cases c3 : (rx + 3 * rd) % 5 < 3 <;>
          cases in012 n (f5Add n qx qd) <;>
          cases in012 n (f5Add n (f5Add n qx qd) qd) <;>
          cases in012 n (f5Add n (f5Add n (f5Add n qx qd) qd) qd) <;>
          simp [c1, c2, c3]
      rw [natFinSum_congr 5 hr, ih_flat qx hqx, natFinSum_mul_right, Nat.mul_one]
      exact h1d ⟨rx, hrx⟩
    have ht4 : T4_f5 (n + 1) (in012 (n + 1)) = 3 ^ (n + 1) := by
      unfold T4_f5
      rw [natFinSum_congr (5 ^ (n + 1)) (fun x hx => by rw [hflat x hx])]
      exact hcard
    have ht3 : T3_f5 (n + 1) (in012 (n + 1)) = 5 ^ (n + 1) := by
      unfold T3_f5
      rw [Nat.pow_succ 5 n, Nat.mul_comm (5 ^ n) 5, natFinSum_base5_split]
      have h1d3 :
          natFinSum (fun rx =>
            if rx < 3 then
              natFinSum (fun rd => if ((rx + rd) % 5 < 3) && ((rx + 2 * rd) % 5 < 3) then 1 else 0) 5
            else 0) 5 = 5 := by
        decide
      have hrx_s : ∀ rx, rx < 5 →
          natFinSum (fun qx =>
            if in012 (n + 1) (rx + 5 * qx) then posDual3_f5 (n + 1) (in012 (n + 1)) (rx + 5 * qx) else 0) (5 ^ n) =
          (if rx < 3 then
            natFinSum (fun rd => if ((rx + rd) % 5 < 3) && ((rx + 2 * rd) % 5 < 3) then 1 else 0) 5
          else 0) * T3_f5 n (in012 n) := by
        intro rx hrx
        have hpt : ∀ qx, qx < 5 ^ n →
            (if in012 (n + 1) (rx + 5 * qx) then posDual3_f5 (n + 1) (in012 (n + 1)) (rx + 5 * qx) else 0) =
            (if rx < 3 then
              natFinSum (fun rd => if ((rx + rd) % 5 < 3) && ((rx + 2 * rd) % 5 < 3) then 1 else 0) 5
            else 0) * (if in012 n qx then posDual3_f5 n (in012 n) qx else 0) := by
          intro qx _
          rw [in012_split n rx qx hrx]
          by_cases h3 : rx < 3
          · simp only [h3, decide_true, Bool.true_and, ite_true]
            cases hq : in012 n qx
            · simp
            · simp only [ite_true]
              unfold posDual3_f5
              rw [Nat.pow_succ 5 n, Nat.mul_comm (5 ^ n) 5, natFinSum_base5_split, ← natFinSum_mul_right]
              apply natFinSum_congr 5
              intro rd hrd
              rw [← natFinSum_mul_left]
              apply natFinSum_congr (5 ^ n)
              intro qd _
              dsimp only
              rw [f5Add_split n rx rd qx qd hrx hrd,
                  f5Add_split n ((rx + rd) % 5) rd (f5Add n qx qd) qd (Nat.mod_lt _ (by omega)) hrd,
                  in012_split n ((rx + rd) % 5) _ (Nat.mod_lt _ (by omega)),
                  in012_split n (((rx + rd) % 5 + rd) % 5) _ (Nat.mod_lt _ (by omega))]
              have e2 : ((rx + rd) % 5 + rd) % 5 = (rx + 2 * rd) % 5 := by omega
              rw [e2]
              by_cases c1 : (rx + rd) % 5 < 3 <;>
                by_cases c2 : (rx + 2 * rd) % 5 < 3 <;>
                cases in012 n (f5Add n qx qd) <;>
                cases in012 n (f5Add n (f5Add n qx qd) qd) <;>
                simp [c1, c2]
          · simp [h3]
        rw [natFinSum_congr (5 ^ n) hpt, natFinSum_mul_left]
        rfl
      rw [natFinSum_congr 5 hrx_s, ih_t3, natFinSum_mul_right, h1d3]
    exact ⟨hcard, hflat, ht4, ht3⟩

/-! ### Part 3: Exact Two-Branch `M03` Sifting Dichotomy (Survives `{0, 1, 2}^n` & All 4-AP-Free Sets) -/

/-- **THEOREM 3 (EXACT TWO-BRANCH `M03` 4-AP BALANCED-DUAL `L^{2^m}` DICHOTOMY)**:
    For ANY finite group of size `N`, ANY subset `A : Nat → Bool`, and ANY dual functions `D3, D4 : Nat → Int`
    with `T_3 = ∑_{x ∈ A} D3(x)` and `T_4 = ∑_{x ∈ A} D4(x) = |A|` (4-AP-free):
      * **Branch 1 (3-AP Deficiency):** `2 * N * T_3 < |A|^3`, OR
      * **Branch 2 (3-AP Abundance ⇒ Unconditional Constant-Factor Balanced `L^{2^m}` Excess):**
        whenever `2 * N^2 <= |A|^3`, for EVERY `m >= 1`:
          `intPow (|A|^4 - 2 * N^2 * |A|) (2^m) <= intPow (2 * N) (2^m) * intPow |A| (2^m - 1) * ∑_{x < N} intPow (|A| * D3 x - N * D4 x) (2^m)`! -/
theorem m03_two_branch_4ap_balanced_dual_dichotomy (N : Nat) (A : Nat → Bool) (D3 D4 : Nat → Int)
    (hfree : intFinSum (fun x => if A x then D4 x else 0) N = intFinSum (fun x => if A x then (1 : Int) else 0) N)
    (hdense : 2 * ((N : Int) * (N : Int)) <= intPow (intFinSum (fun x => if A x then (1 : Int) else 0) N) 3) :
    let aCard := intFinSum (fun x => if A x then (1 : Int) else 0) N
    let T3 := intFinSum (fun x => if A x then D3 x else 0) N
    (2 * (N : Int) * T3 < intPow aCard 3) ∨
    (∀ m, 1 <= m →
      intPow (intPow aCard 4 - 2 * ((N : Int) * (N : Int)) * aCard) (2 ^ m) <=
      intPow (2 * (N : Int)) (2 ^ m) * intPow aCard (2 ^ m - 1) *
      intFinSum (fun x => intPow (aCard * D3 x - (N : Int) * D4 x) (2 ^ m)) N) := by
  intro aCard T3
  if hbr1 : 2 * (N : Int) * T3 < intPow aCard 3 then
    exact Or.inl hbr1
  else
    right
    intro m hm
    have hT3_ge : intPow aCard 3 <= 2 * (N : Int) * T3 := by omega
    have ha_nn : 0 <= aCard := intFinSum_nonneg N (fun x _ => by cases A x <;> simp)
    let S_bal : Nat → Int := fun x => aCard * D3 x - (N : Int) * D4 x
    have hsum_bal : intFinSum (fun x => if A x then S_bal x else 0) N = aCard * T3 - (N : Int) * aCard := by
      have hpt : ∀ x, x < N →
          (if A x then S_bal x else 0) =
          aCard * (if A x then D3 x else 0) - (N : Int) * (if A x then D4 x else 0) := by
        intro x _
        unfold S_bal
        cases A x <;> simp
      rw [intFinSum_congr N hpt, intFinSum_sub, intFinSum_mul_left, intFinSum_mul_left, hfree]
    have hlo_nn : 0 <= intPow aCard 4 - 2 * ((N : Int) * (N : Int)) * aCard := by
      have h1 := Int.mul_le_mul_of_nonneg_right hdense ha_nn
      have h4 : intPow aCard 3 * aCard = intPow aCard 4 := rfl
      rw [h4] at h1
      omega
    have hlo_le :
        intPow aCard 4 - 2 * ((N : Int) * (N : Int)) * aCard <=
        2 * (N : Int) * intFinSum (fun x => if A x then S_bal x else 0) N := by
      rw [hsum_bal, Int.mul_sub]
      have h1 := Int.mul_le_mul_of_nonneg_right hT3_ge ha_nn
      have h4 : intPow aCard 3 * aCard = intPow aCard 4 := rfl
      rw [h4] at h1
      have h2 : 2 * (N : Int) * (aCard * T3) = 2 * (N : Int) * T3 * aCard := by
        rw [Int.mul_comm aCard T3, ← Int.mul_assoc]
      have h3 : 2 * (N : Int) * ((N : Int) * aCard) = 2 * ((N : Int) * (N : Int)) * aCard := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc 2 (N : Int) (N : Int)]
      rw [h2, h3]
      omega
    have hpow := intPow_mono_nonneg _ _ hlo_nn hlo_le (2 ^ m)
    rw [intPow_mul] at hpow
    have hhold := int_holder_pow2_subset N A S_bal m hm
    have h2N_nn : 0 <= intPow (2 * (N : Int)) (2 ^ m) :=
      intPow_nonneg_of_nonneg (2 * (N : Int)) (by omega) (2 ^ m)
    have hfin := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hhold h2N_nn)
    rw [← Int.mul_assoc (intPow (2 * (N : Int)) (2 ^ m))] at hfin
    exact hfin

/-! ### Part 4: Direct 4-AP-Freeness, All-`L^p` Flatness Refutation, and Non-Vacuity Witnesses -/

/-- Direct `Prop`-level 4-AP-freeness of `A_n = {0, 1, 2}^n ⊆ F_5^n` for every dimension `n`:
    if `x, x + d, x + 2d, x + 3d ∈ A_n` with `x, d < 5^n`, then necessarily `d = 0`. -/
theorem in012_4ap_free_all_n :
    ∀ n x d, x < 5 ^ n → d < 5 ^ n →
      in012 n x = true →
      in012 n (f5Add n x d) = true →
      in012 n (f5Add n (f5Add n x d) d) = true →
      in012 n (f5Add n (f5Add n (f5Add n x d) d) d) = true →
      d = 0
  | 0, _, d, _, hd, _, _, _, _ => by
    simp at hd
    exact hd
  | n + 1, x, d, hx, hd, h0, h1, h2, h3 => by
    let rx := x % 5
    let qx := x / 5
    let rd := d % 5
    let qd := d / 5
    have hrx : rx < 5 := Nat.mod_lt x (by omega)
    have hrd : rd < 5 := Nat.mod_lt d (by omega)
    have hqx : qx < 5 ^ n := by
      rw [Nat.pow_succ] at hx
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
    have hqd : qd < 5 ^ n := by
      rw [Nat.pow_succ] at hd
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hd
    have hx_eq : x = rx + 5 * qx := by
      unfold rx qx
      omega
    have hd_eq : d = rd + 5 * qd := by
      unfold rd qd
      omega
    rw [hx_eq] at h0 h1 h2 h3
    rw [hd_eq] at h1 h2 h3
    rw [in012_split n rx qx hrx] at h0
    rw [f5Add_split n rx rd qx qd hrx hrd] at h1 h2 h3
    rw [f5Add_split n ((rx + rd) % 5) rd (f5Add n qx qd) qd (Nat.mod_lt _ (by omega)) hrd] at h2 h3
    rw [f5Add_split n (((rx + rd) % 5 + rd) % 5) rd (f5Add n (f5Add n qx qd) qd) qd (Nat.mod_lt _ (by omega)) hrd] at h3
    rw [in012_split n ((rx + rd) % 5) _ (Nat.mod_lt _ (by omega))] at h1
    rw [in012_split n (((rx + rd) % 5 + rd) % 5) _ (Nat.mod_lt _ (by omega))] at h2
    rw [in012_split n ((((rx + rd) % 5 + rd) % 5 + rd) % 5) _ (Nat.mod_lt _ (by omega))] at h3
    have ⟨hr0, hq0⟩ := Bool.and_eq_true_iff.mp h0
    have ⟨hr1, hq1⟩ := Bool.and_eq_true_iff.mp h1
    have ⟨hr2, hq2⟩ := Bool.and_eq_true_iff.mp h2
    have ⟨hr3, hq3⟩ := Bool.and_eq_true_iff.mp h3
    have h1d : ∀ a b : Fin 5,
        decide (a.val < 3) = true →
        decide ((a.val + b.val) % 5 < 3) = true →
        decide (((a.val + b.val) % 5 + b.val) % 5 < 3) = true →
        decide ((((a.val + b.val) % 5 + b.val) % 5 + b.val) % 5 < 3) = true →
        b.val = 0 := by
      decide
    have hrd0 : rd = 0 := h1d ⟨rx, hrx⟩ ⟨rd, hrd⟩ hr0 hr1 hr2 hr3
    have hqd0 : qd = 0 := in012_4ap_free_all_n n qx qd hqx hqd hq0 hq1 hq2 hq3
    omega

/-- Explicit all-moment refutation of naive positive-dual `L^p` excess on `F_5^n`:
    for EVERY dimension `n` and EVERY integer moment `p`,
    (1) `∑_{x < 5^n} (posDual4_f5 n (in012 n) x)^p = 5^n`, and
    (2) for every `p >= 1`, the centered `p`-th moment vanishes identically:
        `∑_{x < 5^n} (posDual4_f5 n (in012 n) x - 1)^p = 0`. -/
theorem m03_flat_positive_dual_all_lp_flat (n p : Nat) :
    intFinSum (fun x => intPow ((posDual4_f5 n (in012 n) x : Nat) : Int) p) (5 ^ n) = ((5 ^ n : Nat) : Int) ∧
    (1 <= p →
      intFinSum (fun x => intPow (((posDual4_f5 n (in012 n) x : Nat) : Int) - 1) p) (5 ^ n) = 0) := by
  have hflat := (m03_flat_positive_dual_disproof_all_n n).2.1
  have hone : ∀ k, intPow (1 : Int) k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih => simp [intPow, ih]
  have hsum1 : ∀ k, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      simp only [intFinSum]
      rw [ih]
      omega
  constructor
  · have hc1 : ∀ x, x < 5 ^ n → intPow ((posDual4_f5 n (in012 n) x : Nat) : Int) p = 1 := by
      intro x hx
      rw [hflat x hx]
      exact hone p
    rw [intFinSum_congr (5 ^ n) hc1]
    exact hsum1 (5 ^ n)
  · intro hp
    have hzero_p : intPow (0 : Int) p = 0 := by
      cases p with
      | zero => omega
      | succ r => simp [intPow]
    have hc0 : ∀ x, x < 5 ^ n → intPow (((posDual4_f5 n (in012 n) x : Nat) : Int) - 1) p = 0 := by
      intro x hx
      rw [hflat x hx]
      change intPow ((1 : Int) - 1) p = 0
      rw [Int.sub_self, hzero_p]
    rw [intFinSum_congr (5 ^ n) hc0]
    exact intFinSum_zero (5 ^ n)

theorem natFinSum_cast_eq_intFinSum (f : Nat → Nat) :
    ∀ k, (natFinSum f k : Int) = intFinSum (fun i => (f i : Int)) k
  | 0 => rfl
  | k + 1 => by
    simp only [natFinSum, intFinSum, Int.natCast_add]
    rw [natFinSum_cast_eq_intFinSum f k]

theorem two_mul_pow25_lt_pow27 : ∀ n, 10 <= n → 2 * 25 ^ n < 27 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 9
    · subst hk
      decide
    · have hk10 : 10 <= k := by omega
      have hih := ih hk10
      have hstep : 2 * 25 ^ (k + 1) = (2 * 25 ^ k) * 25 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have h27 : 27 ^ (k + 1) = 27 ^ k * 27 := Nat.pow_succ 27 k
      rw [hstep, h27]
      have h1 : (2 * 25 ^ k) * 25 < 27 ^ k * 25 := Nat.mul_lt_mul_of_pos_right hih (by omega)
      have h2 : 27 ^ k * 25 <= 27 ^ k * 27 := Nat.mul_le_mul_left (27 ^ k) (by omega)
      omega

/-- Exact all-`n >= 10` instantiation of `m03_two_branch_4ap_balanced_dual_dichotomy`
    on the genuine 4-AP-free product family `A_n = {0, 1, 2}^n ⊆ F_5^n` with its actual
    3-AP and 4-AP dual functions: both `hfree` and `hdense` hold, AND `A_n` strictly
    triggers Branch 1 (3-AP deficiency). -/
theorem m03_flat_dual_satisfies_dichotomy_branch1 (n : Nat) (hn : 10 <= n) :
    let N := 5 ^ n
    let A := in012 n
    let D3 : Nat → Int := fun x => (posDual3_f5 n A x : Int)
    let D4 : Nat → Int := fun x => (posDual4_f5 n A x : Int)
    let aCard := intFinSum (fun x => if A x then (1 : Int) else 0) N
    let T3 := intFinSum (fun x => if A x then D3 x else 0) N
    let T4 := intFinSum (fun x => if A x then D4 x else 0) N
    T4 = aCard ∧
    2 * ((N : Int) * (N : Int)) <= intPow aCard 3 ∧
    2 * (N : Int) * T3 < intPow aCard 3 := by
  have ⟨hcard, _, ht4, ht3⟩ := m03_flat_positive_dual_disproof_all_n n
  dsimp only
  have ha : intFinSum (fun x => if in012 n x then (1 : Int) else 0) (5 ^ n) = ((3 ^ n : Nat) : Int) := by
    have h1 := natFinSum_cast_eq_intFinSum (fun x => if in012 n x then 1 else 0) (5 ^ n)
    have h2 : intFinSum (fun x => ((if in012 n x then 1 else 0 : Nat) : Int)) (5 ^ n) =
              intFinSum (fun x => if in012 n x then (1 : Int) else 0) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases in012 n x <;> simp
    rw [← h2, ← h1]
    exact congrArg (fun v : Nat => (v : Int)) hcard
  have h4 : intFinSum (fun x => if in012 n x then (posDual4_f5 n (in012 n) x : Int) else 0) (5 ^ n) =
            ((3 ^ n : Nat) : Int) := by
    have h1 := natFinSum_cast_eq_intFinSum
      (fun x => if in012 n x then posDual4_f5 n (in012 n) x else 0) (5 ^ n)
    have h2 : intFinSum (fun x => ((if in012 n x then posDual4_f5 n (in012 n) x else 0 : Nat) : Int)) (5 ^ n) =
              intFinSum (fun x => if in012 n x then (posDual4_f5 n (in012 n) x : Int) else 0) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases in012 n x <;> simp
    rw [← h2, ← h1]
    exact congrArg (fun v : Nat => (v : Int)) ht4
  have h3 : intFinSum (fun x => if in012 n x then (posDual3_f5 n (in012 n) x : Int) else 0) (5 ^ n) =
            ((5 ^ n : Nat) : Int) := by
    have h1 := natFinSum_cast_eq_intFinSum
      (fun x => if in012 n x then posDual3_f5 n (in012 n) x else 0) (5 ^ n)
    have h2 : intFinSum (fun x => ((if in012 n x then posDual3_f5 n (in012 n) x else 0 : Nat) : Int)) (5 ^ n) =
              intFinSum (fun x => if in012 n x then (posDual3_f5 n (in012 n) x : Int) else 0) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases in012 n x <;> simp
    rw [← h2, ← h1]
    exact congrArg (fun v : Nat => (v : Int)) ht3
  have hpow25 : ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) = ((25 ^ n : Nat) : Int) := by
    have hnat : 5 ^ n * 5 ^ n = 25 ^ n := by
      rw [← Nat.mul_pow]
    exact_mod_cast hnat
  have hpow27 : intPow ((3 ^ n : Nat) : Int) 3 = ((27 ^ n : Nat) : Int) := by
    have hnat : 3 ^ n * 3 ^ n * 3 ^ n = 27 ^ n := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    simp only [intPow, Int.one_mul]
    exact_mod_cast hnat
  have hstrict : (2 : Int) * ((25 ^ n : Nat) : Int) < ((27 ^ n : Nat) : Int) := by
    have hnat := two_mul_pow25_lt_pow27 n hn
    exact_mod_cast hnat
  rw [ha, h4, h3, hpow27]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hpow25]
    omega
  · rw [Int.mul_assoc, hpow25]
    exact hstrict

/-- Non-vacuity witness for Branch 2 of `m03_two_branch_4ap_balanced_dual_dichotomy`:
    exhibits `(N, A, D3, D4)` satisfying `hfree`, `hdense`, and `¬ (2 * N * T3 < aCard^3)`,
    for which Branch 2 holds for all `m >= 1` with strictly positive left-hand side. -/
theorem nonvacuity_two_branch_branch2 :
    ∃ (N : Nat) (A : Nat → Bool) (D3 D4 : Nat → Int),
      let aCard := intFinSum (fun x => if A x then (1 : Int) else 0) N
      let T3 := intFinSum (fun x => if A x then D3 x else 0) N
      intFinSum (fun x => if A x then D4 x else 0) N = aCard ∧
      2 * ((N : Int) * (N : Int)) <= intPow aCard 3 ∧
      ¬ (2 * (N : Int) * T3 < intPow aCard 3) ∧
      (∀ m, 1 <= m →
        0 < intPow (intPow aCard 4 - 2 * ((N : Int) * (N : Int)) * aCard) (2 ^ m) ∧
        intPow (intPow aCard 4 - 2 * ((N : Int) * (N : Int)) * aCard) (2 ^ m) <=
        intPow (2 * (N : Int)) (2 ^ m) * intPow aCard (2 ^ m - 1) *
        intFinSum (fun x => intPow (aCard * D3 x - (N : Int) * D4 x) (2 ^ m)) N) := by
  refine ⟨3, fun _ => true, fun _ => 2, fun _ => 1, ?_⟩
  have hfree : intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3 =
               intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3 := rfl
  have hcard : intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3 = 3 := by
    simp [intFinSum]
  have hT3 : intFinSum (fun x => if (fun _ : Nat => true) x then (2 : Int) else 0) 3 = 6 := by
    simp [intFinSum]
  have hdense : 2 * ((3 : Int) * (3 : Int)) <=
      intPow (intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3) 3 := by
    rw [hcard]
    simp [intPow]
  have hnot1 : ¬ (2 * (3 : Int) *
      intFinSum (fun x => if (fun _ : Nat => true) x then (2 : Int) else 0) 3 <
      intPow (intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3) 3) := by
    rw [hcard, hT3]
    simp [intPow]
  have hbr := m03_two_branch_4ap_balanced_dual_dichotomy 3 (fun _ => true) (fun _ => 2) (fun _ => 1) hfree hdense
  have hbr2 : ∀ m, 1 <= m →
      intPow (intPow (intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3) 4 -
        2 * ((3 : Int) * (3 : Int)) * intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3) (2 ^ m) <=
      intPow (2 * (3 : Int)) (2 ^ m) *
        intPow (intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3) (2 ^ m - 1) *
        intFinSum (fun x => intPow
          (intFinSum (fun x => if (fun _ : Nat => true) x then (1 : Int) else 0) 3 * 2 - (3 : Int) * 1) (2 ^ m)) 3 := by
    cases hbr with
    | inl h1 => exact absurd h1 hnot1
    | inr h2 => exact h2
  have hpos_pow : ∀ k, 0 < intPow (27 : Int) k := by
    intro k
    induction k with
    | zero => simp [intPow]
    | succ r ih =>
      simp only [intPow]
      exact Int.mul_pos ih (by omega)
  refine ⟨hfree, hdense, hnot1, fun m hm => ⟨?_, hbr2 m hm⟩⟩
  rw [hcard]
  have hbase : intPow (3 : Int) 4 - 2 * (((3 : Nat) : Int) * ((3 : Nat) : Int)) * 3 = 27 := by
    simp [intPow]
  rw [hbase]
  exact hpos_pow (2 ^ m)

end Erdos142.M03FlatDualTwoBranch
