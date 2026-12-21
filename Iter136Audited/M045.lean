set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M045 — Unbounded-Majorant 4-AP `U^3` GvN & Rényi-2 Entropic Sifting on `F_5^n`

- **Original atlas filename:** `Majorant_Entropic_U3_SiftingCore.lean`
- **Namespace:** `Erdos142.MajorantEntropicU3`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module establishes a
new asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic/syntax bugs (single-line `have ... := by ...; ...`
semicolon scoping, `intFinSum_swap` zero-case rewriting, `Int.le_total 1 S` boundary
case at `S = 1`, `let`-binding atom mismatches inside `omega`, reversed direction of
`intFinSum_f5Scale_eq` in `hA2`, `((5 ^ n : Nat) : Int)` vs `(5 : Int) ^ n` cast
coercion in `hB2`, deprecated `Int.ofNat_nonneg`, and dependent-context `induction`
inside `majorant_pattern_free_entropic_lb`). No mathematical defects were found in
any of the 32 original theorem statements. All 32 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by
three small auxiliary arithmetic lemmas (`intFinSum_indicator`, `f5Scale_zero`,
`f5Add_zero_right`), an exact constant-function tightness check for the 4-AP `U^3`
inequality (`f5_4ap_gvn_exact_const_eq`), and concrete non-vacuity witnesses
(`nonvacuity_f5_4ap_gvn_unbounded_majorant`,
`nonvacuity_majorant_pattern_free_entropic_lb`).

**Exact formal boundary:** This module machine-checks exact integer inequalities on
`F_5^n` for all `n : Nat`:
1. Weighted, unweighted, and inductively lifted integer Cauchy-Schwarz inequalities,
   together with base-5 vector-space arithmetic (`f5Add`, `f5Scale`) and exact
   translation and nonzero-dilation invariance of finite signed sums over `F_5^n`.
2. The sharp bound-free 4-AP `U^3` Generalized von Neumann inequality
   `T4^8 <= 5^n * L2(f0)^4 * L2(f1)^4 * U2(f2^2) * U3(f3)` (achieving exact equality
   on constant functions) and its pointwise-majorant corollary for any nonnegative
   majorant `nu >= 0` dominating `|f0|, |f1|, |f2| <= nu` (without `||nu||_∞`,
   retaining dependence on `L2(nu)` and `U2(nu^2)`).
3. Cleared-denominator non-negativity of the weighted discrete variance / chi-square
   (Rényi-2) divergence numerator `W * E_D - S_D^2 >= 0`, the majorant-weighted
   pattern sifting bound `(SA * SD - W * Tpat)^2 <= SA * (W - SA) * (W * ED - SD^2)`
   for arbitrary 4-term linear patterns `(0, c1, c2, c3)` on `F_5^n`, and its
   specialization to `(0, c1, c2, c3)`-free indicator sets `A ⊆ F_5^n`.

This file does not construct pseudorandom majorants, prove relative Szemerédi /
Green-Tao transference, or establish density-increment bounds for 4-AP-free subsets.
-/

namespace Erdos142.MajorantEntropicU3

/-! ### Part 1: Finite Sums, Weighted Cauchy-Schwarz & Exact `F_5^n` Scaling -/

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

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sq_le_sq_abs {x y : Int} (hlo : -y <= x) (hhi : x <= y) : x * x <= y * y := by
  have h1 : 0 <= (y - x) * (y + x) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Exact weighted 1D integer Cauchy-Schwarz (zero square roots, valid for any nonnegative weight `w >= 0`):
    `(∑ w_i * D_i)^2 <= (∑ w_i) * (∑ w_i * D_i^2)`. -/
theorem int_weighted_cs_1d (w D : Nat → Int) (m : Nat) (hw : ∀ i, i < m → 0 <= w i) :
    (intFinSum (fun i => w i * D i) m) * (intFinSum (fun i => w i * D i) m) <=
    (intFinSum w m) * (intFinSum (fun i => w i * (D i * D i)) m) := by
  let S := intFinSum (fun i => w i * D i) m
  let W := intFinSum w m
  let E := intFinSum (fun i => w i * (D i * D i)) m
  have hW : 0 <= W := intFinSum_nonneg m hw
  have hE : 0 <= E := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * W + 2 * (t * s) * S + (s * s) * E := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i hi => Int.mul_nonneg (hw i hi) (int_sq_nonneg (t + s * D i)))
    have he : intFinSum (fun i => w i * ((t + s * D i) * (t + s * D i))) m =
              (t * t) * W + 2 * (t * s) * S + (s * s) * E := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            w i * ((t + s * D i) * (t + s * D i)) =
            (t * t) * w i + (2 * (t * s)) * (w i * D i) + (s * s) * (w i * (D i * D i))),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hE0 : E = 0
  · have h1 := hq 1 (-(W + 1) * S)
    simp only [hE0, Int.mul_zero, Int.add_zero] at h1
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
        have hm : (W + 1) * 1 <= (W + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * W + 2 * (1 * (-(W + 1) * S)) * S = W - 2 * ((W + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= W * E
    rw [hS0, hE0]
    simp
  · have hEpos : 0 < E := by omega
    have h1 := hq E (-S)
    have hid : (E * E) * W + 2 * (E * (-S)) * S + ((-S) * (-S)) * E = E * (W * E - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= W * E
    · exact hle
    · exfalso
      have hneg : E * (W * E - S * S) < 0 := Int.mul_neg_of_pos_of_neg hEpos (by omega)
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

theorem int_cs_lift (SA_i SB_i SAB_i : Nat → Int) (m : Nat)
    (hdom : ∀ i, i < m → 0 <= SA_i i ∧ 0 <= SB_i i ∧ SAB_i i * SAB_i i <= SA_i i * SB_i i) :
    (intFinSum SAB_i m) * (intFinSum SAB_i m) <= (intFinSum SA_i m) * (intFinSum SB_i m) := by
  induction m with
  | zero => simp [intFinSum]
  | succ q ihq =>
    let SA := intFinSum SA_i q
    let SB := intFinSum SB_i q
    let SAB := intFinSum SAB_i q
    have ih : SAB * SAB <= SA * SB := ihq (fun i hi => hdom i (Nat.lt_succ_of_lt hi))
    have hq := hdom q (Nat.lt_succ_self q)
    have hSA : 0 <= SA := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).1)
    have hSB : 0 <= SB := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).2.1)
    have hcr : 2 * SAB * SAB_i q <= SA * SB_i q + SA_i q * SB := by
      have hsum_nn : 0 <= SA * SB_i q + SA_i q * SB :=
        Int.add_nonneg (Int.mul_nonneg hSA hq.2.1) (Int.mul_nonneg hq.1 hSB)
      by_cases hneg : 2 * SAB * SAB_i q <= 0
      · omega
      · have hsq_le : (2 * SAB * SAB_i q) * (2 * SAB * SAB_i q) <=
                      (SA * SB_i q + SA_i q * SB) * (SA * SB_i q + SA_i q * SB) := by
          have hprod : (SAB * SAB) * (SAB_i q * SAB_i q) <= (SA * SB) * (SA_i q * SB_i q) :=
            Int.mul_le_mul ih hq.2.2 (int_sq_nonneg _) (Int.mul_nonneg hSA hSB)
          have hdiff := int_sq_nonneg (SA * SB_i q - SA_i q * SB)
          have hid : (SA * SB_i q + SA_i q * SB) * (SA * SB_i q + SA_i q * SB) -
                     (2 * SAB * SAB_i q) * (2 * SAB * SAB_i q) =
                     (SA * SB_i q - SA_i q * SB) * (SA * SB_i q - SA_i q * SB) +
                     4 * ((SA * SB) * (SA_i q * SB_i q) - (SAB * SAB) * (SAB_i q * SAB_i q)) := by grind
          omega
        by_cases hgt : SA * SB_i q + SA_i q * SB < 2 * SAB * SAB_i q
        · exfalso
          have hlt1 := Int.mul_lt_mul_of_pos_left hgt (by omega : 0 < 2 * SAB * SAB_i q)
          have hlt2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) hsum_nn
          omega
        · omega
    simp only [intFinSum]
    change (SAB + SAB_i q) * (SAB + SAB_i q) <= (SA + SA_i q) * (SB + SB_i q)
    have hre : (SA + SA_i q) * (SB + SB_i q) - (SAB + SAB_i q) * (SAB + SAB_i q) =
               (SA * SB - SAB * SAB) + (SA_i q * SB_i q - SAB_i q * SAB_i q) +
               (SA * SB_i q + SA_i q * SB - 2 * SAB * SAB_i q) := by grind
    omega

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_base5_split f m]
    simp only [intFinSum]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Scale : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, x => (c * (x % 5)) % 5 + 5 * f5Scale n c (x / 5)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add, Nat.pow_succ]
    have := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by omega
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by omega
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    omega

theorem f5Add_zero_right : ∀ n y, y < 5 ^ n → f5Add n y 0 = y
  | 0, y, hy => by
    simp at hy
    simp [f5Add, hy]
  | n + 1, y, hy => by
    simp only [f5Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    have hq : y / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at hy
      omega
    rw [f5Add_zero_right n (y / 5) hq]
    omega

theorem f5Scale_zero : ∀ n c, f5Scale n c 0 = 0
  | 0, _ => rfl
  | n + 1, c => by
    simp [f5Scale, f5Scale_zero n c]

theorem f5Scale_one : ∀ n x, x < 5 ^ n → f5Scale n 1 x = x
  | 0, x, hx => by
    simp at hx
    simp [f5Scale, hx]
  | n + 1, x, hx => by
    simp only [f5Scale, Nat.one_mul, Nat.mod_mod]
    have hq : x / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at hx
      omega
    rw [f5Scale_one n (x / 5) hq]
    omega

theorem f5Scale_add : ∀ n c x y, f5Scale n c (f5Add n x y) = f5Add n (f5Scale n c x) (f5Scale n c y)
  | 0, _, _, _ => rfl
  | n + 1, c, x, y => by
    simp only [f5Scale, f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm2 : ((c * (x % 5)) % 5 + 5 * f5Scale n c (x / 5)) % 5 = (c * (x % 5)) % 5 := by omega
    have hd2 : ((c * (x % 5)) % 5 + 5 * f5Scale n c (x / 5)) / 5 = f5Scale n c (x / 5) := by omega
    have hm3 : ((c * (y % 5)) % 5 + 5 * f5Scale n c (y / 5)) % 5 = (c * (y % 5)) % 5 := by omega
    have hd3 : ((c * (y % 5)) % 5 + 5 * f5Scale n c (y / 5)) / 5 = f5Scale n c (y / 5) := by omega
    rw [hm1, hd1, hm2, hd2, hm3, hd3, f5Scale_add n c (x / 5) (y / 5)]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem f5Scale_add_coeff : ∀ n c1 c2 x, f5Scale n (c1 + c2) x = f5Add n (f5Scale n c1 x) (f5Scale n c2 x)
  | 0, _, _, _ => rfl
  | n + 1, c1, c2, x => by
    simp only [f5Scale, f5Add]
    have hm1 : ((c1 * (x % 5)) % 5 + 5 * f5Scale n c1 (x / 5)) % 5 = (c1 * (x % 5)) % 5 := by omega
    have hd1 : ((c1 * (x % 5)) % 5 + 5 * f5Scale n c1 (x / 5)) / 5 = f5Scale n c1 (x / 5) := by omega
    have hm2 : ((c2 * (x % 5)) % 5 + 5 * f5Scale n c2 (x / 5)) % 5 = (c2 * (x % 5)) % 5 := by omega
    have hd2 : ((c2 * (x % 5)) % 5 + 5 * f5Scale n c2 (x / 5)) / 5 = f5Scale n c2 (x / 5) := by omega
    rw [hm1, hd1, hm2, hd2, f5Scale_add_coeff n c1 c2 (x / 5)]
    congr 1
    rw [Nat.add_mul, Nat.add_mod]

theorem intFinSum_f5Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f5Add n x t)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f, t => by simp [intFinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
        intFinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Add (n + 1) (r + 5 * q) t) = f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
        intro q _
        simp only [f5Add]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Add_eq n (fun q => f ((r + t % 5) % 5 + 5 * q)) (t / 5)
    rw [intFinSum_congr 5 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change intFinSum (fun r => S ((r + t % 5) % 5)) 5 = intFinSum S 5
    match ht with
    | Or.inl h0 =>
      simp [h0, intFinSum]
    | Or.inr (Or.inl h1) =>
      simp [h1, intFinSum]
      omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp [h2, intFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp [h3, intFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      simp [h4, intFinSum]
      omega

theorem intFinSum_f5Scale_eq (c : Nat) (hc : c % 5 ≠ 0) :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f5Scale n c x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f => by simp [intFinSum, f5Scale]
  | n + 1, f => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Scale (n + 1) c (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((c * r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hcon : ∀ q, q < 5 ^ n →
          f (f5Scale (n + 1) c (r + 5 * q)) = f ((c * r) % 5 + 5 * f5Scale n c q) := by
        intro q _
        simp only [f5Scale]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hcon]
      exact intFinSum_f5Scale_eq c hc n (fun q => f ((c * r) % 5 + 5 * q))
    rw [intFinSum_congr 5 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have hcm : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    have hmod_r : ∀ r, (c * r) % 5 = ((c % 5) * r) % 5 := fun r => by
      rw [Nat.mul_mod, Nat.mul_mod (c % 5) r, Nat.mod_mod]
    change intFinSum (fun r => S ((c * r) % 5)) 5 = intFinSum S 5
    rw [intFinSum_congr 5 (fun r _ => by rw [hmod_r])]
    match hcm with
    | Or.inl h1 =>
      simp [h1, intFinSum]
    | Or.inr (Or.inl h2) =>
      simp [h2, intFinSum]
      omega
    | Or.inr (Or.inr (Or.inl h3)) =>
      simp [h3, intFinSum]
      omega
    | Or.inr (Or.inr (Or.inr h4)) =>
      simp [h4, intFinSum]
      omega

/-! ### Part 2: Exact Bound-Free & Unbounded-Majorant 4-AP `U^3` GvN on `F_5^n` -/

def f5Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f5Add n x h)
def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)
def U1_f5 (n : Nat) (f : Nat → Int) : Int := let s := intFinSum f (5 ^ n); s * s
def U2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U1_f5 n (f5Deriv n f h)) (5 ^ n)
def U3_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f5 n (f5Deriv n f h)) (5 ^ n)
def T4_f5 (n : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) (5 ^ n)) (5 ^ n)

theorem U1_f5_eq_double_sum (n : Nat) (f : Nat → Int) :
    U1_f5 n f = intFinSum (fun x => intFinSum (fun h => f x * f (f5Add n x h)) (5 ^ n)) (5 ^ n) := by
  unfold U1_f5
  dsimp only
  rw [← intFinSum_mul_right]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [← intFinSum_mul_left]
  have hc : (fun h => f x * f (f5Add n x h)) = (fun h => f x * f (f5Add n h x)) := by
    funext h
    rw [f5Add_comm]
  rw [hc, intFinSum_f5Add_eq n (fun y => f x * f y) x]

theorem U2_f5_eq_triple_sum (n : Nat) (f : Nat → Int) :
    U2_f5 n f = intFinSum (fun z => intFinSum (fun h1 => intFinSum (fun h2 =>
      f5Deriv n (f5Deriv n f h1) h2 z) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
  unfold U2_f5
  have h1 : ∀ h1, h1 < 5 ^ n →
      U1_f5 n (f5Deriv n f h1) =
      intFinSum (fun z => intFinSum (fun h2 => f5Deriv n (f5Deriv n f h1) h2 z) (5 ^ n)) (5 ^ n) :=
    fun h1 _ => U1_f5_eq_double_sum n (f5Deriv n f h1)
  rw [intFinSum_congr (5 ^ n) h1, intFinSum_swap]

/-- Exact bound-free 4-AP `U^3` Generalized von Neumann inequality on `F_5^n`:
    `T4^8 <= 5^n * L2(f0)^4 * L2(f1)^4 * U2(f2^2) * U3(f3)` (exact equality at `f_j ≡ c`). -/
theorem f5_4ap_gvn_exact_boundfree (n : Nat) (f0 f1 f2 f3 : Nat → Int) :
    (T4_f5 n f0 f1 f2 f3) ^ 8 <=
      (5 ^ n : Int) * (L2_f5 n f0) ^ 4 * (L2_f5 n f1) ^ 4 * U2_f5 n (fun x => f2 x * f2 x) * U3_f5 n f3 := by
  let M := 5 ^ n
  let S1 : Int := intFinSum (fun y => intFinSum (fun h1 => intFinSum (fun d =>
    f5Deriv n f1 h1 y * f5Deriv n f2 (f5Scale n 2 h1) (f5Add n y d) *
    f5Deriv n f3 (f5Scale n 3 h1) (f5Add n y (f5Scale n 2 d))) M) M) M
  have hstep1 : T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3 <= L2_f5 n f0 * S1 := by
    have hcs := int_cs_1d f0 (fun x => intFinSum (fun d =>
      f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M) M
    have hT : T4_f5 n f0 f1 f2 f3 = intFinSum (fun x => f0 x * intFinSum (fun d =>
      f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M) M := by
      unfold T4_f5
      apply intFinSum_congr M
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro d _
      grind
    rw [← hT] at hcs
    have hS1_eq : intFinSum (fun x =>
        (intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M) *
        (intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M)) M = S1 := by
      have hexp : ∀ x, x < M →
          (intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M) *
          (intFinSum (fun d => f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) M) =
          intFinSum (fun d => intFinSum (fun h1 =>
            f5Deriv n f1 h1 (f5Add n x d) * f5Deriv n f2 (f5Scale n 2 h1) (f5Add n (f5Add n x d) d) *
            f5Deriv n f3 (f5Scale n 3 h1) (f5Add n (f5Add n x d) (f5Scale n 2 d))) M) M := by
        intro x _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d hd
        rw [← intFinSum_mul_left]
        have hsh := intFinSum_f5Add_eq n (fun d2 =>
          (f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) * f3 (f5Add n x (f5Scale n 3 d))) *
          (f1 (f5Add n x d2) * f2 (f5Add n x (f5Scale n 2 d2)) * f3 (f5Add n x (f5Scale n 3 d2)))) d
        rw [← hsh]
        apply intFinSum_congr M
        intro h1 _
        unfold f5Deriv
        have e1 : f5Add n x (f5Add n h1 d) = f5Add n (f5Add n x d) h1 := by
          rw [f5Add_comm n h1 d, f5Add_assoc]
        have e2 : f5Add n x (f5Scale n 2 d) = f5Add n (f5Add n x d) d := by
          have hs : f5Scale n 2 d = f5Add n (f5Scale n 1 d) (f5Scale n 1 d) := f5Scale_add_coeff n 1 1 d
          rw [hs, f5Scale_one n d hd, f5Add_assoc]
        have e2' : f5Add n x (f5Scale n 2 (f5Add n h1 d)) = f5Add n (f5Add n (f5Add n x d) d) (f5Scale n 2 h1) := by
          rw [f5Scale_add, f5Add_comm n (f5Scale n 2 h1), ← f5Add_assoc, e2]
        have e3 : f5Add n x (f5Scale n 3 d) = f5Add n (f5Add n x d) (f5Scale n 2 d) := by
          have hs : f5Scale n 3 d = f5Add n (f5Scale n 1 d) (f5Scale n 2 d) := f5Scale_add_coeff n 1 2 d
          rw [hs, f5Scale_one n d hd, f5Add_assoc]
        have e3' : f5Add n x (f5Scale n 3 (f5Add n h1 d)) = f5Add n (f5Add n (f5Add n x d) (f5Scale n 2 d)) (f5Scale n 3 h1) := by
          rw [f5Scale_add, f5Add_comm n (f5Scale n 3 h1), ← f5Add_assoc, e3]
        rw [e1, e2, e2', e3, e3']
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsw : ∀ d, d < M →
          intFinSum (fun x => intFinSum (fun h1 =>
            f5Deriv n f1 h1 (f5Add n x d) * f5Deriv n f2 (f5Scale n 2 h1) (f5Add n (f5Add n x d) d) *
            f5Deriv n f3 (f5Scale n 3 h1) (f5Add n (f5Add n x d) (f5Scale n 2 d))) M) M =
          intFinSum (fun y => intFinSum (fun h1 =>
            f5Deriv n f1 h1 y * f5Deriv n f2 (f5Scale n 2 h1) (f5Add n y d) *
            f5Deriv n f3 (f5Scale n 3 h1) (f5Add n y (f5Scale n 2 d))) M) M :=
        fun d _ => intFinSum_f5Add_eq n (fun y => intFinSum (fun h1 =>
          f5Deriv n f1 h1 y * f5Deriv n f2 (f5Scale n 2 h1) (f5Add n y d) *
          f5Deriv n f3 (f5Scale n 3 h1) (f5Add n y (f5Scale n 2 d))) M) d
      rw [intFinSum_congr M hsw, intFinSum_swap]
      apply intFinSum_congr M
      intro y _
      exact intFinSum_swap _ M M
    rw [hS1_eq] at hcs
    exact hcs
  let S2 : Int := intFinSum (fun h1 => intFinSum (fun z => intFinSum (fun h2 => intFinSum (fun d =>
    f5Deriv n (f5Deriv n f2 (f5Scale n 2 h1)) h2 z *
    f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2) (f5Add n z d)) M) M) M) M
  have hstep2 : S1 * S1 <= (L2_f5 n f1 * L2_f5 n f1) * S2 := by
    let a1 : Nat → Nat → Int := fun y h1 => f5Deriv n f1 h1 y
    let b1 : Nat → Nat → Int := fun y h1 => intFinSum (fun d =>
      f5Deriv n f2 (f5Scale n 2 h1) (f5Add n y d) * f5Deriv n f3 (f5Scale n 3 h1) (f5Add n y (f5Scale n 2 d))) M
    have hcs := int_cs_lift
      (fun y => intFinSum (fun h1 => a1 y h1 * a1 y h1) M)
      (fun y => intFinSum (fun h1 => b1 y h1 * b1 y h1) M)
      (fun y => intFinSum (fun h1 => a1 y h1 * b1 y h1) M) M
      (fun y _ => ⟨intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                   intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                   int_cs_1d (a1 y) (b1 y) M⟩)
    have hS1_rew : S1 = intFinSum (fun y => intFinSum (fun h1 => a1 y h1 * b1 y h1) M) M := by
      unfold S1 a1 b1
      apply intFinSum_congr M
      intro y _
      apply intFinSum_congr M
      intro h1 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro d _
      grind
    have hA1 : intFinSum (fun y => intFinSum (fun h1 => a1 y h1 * a1 y h1) M) M = L2_f5 n f1 * L2_f5 n f1 := by
      unfold a1 f5Deriv L2_f5
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro y _
      have hc : ∀ h1, h1 < M →
          (f1 y * f1 (f5Add n y h1)) * (f1 y * f1 (f5Add n y h1)) =
          (f1 y * f1 y) * (f1 (f5Add n h1 y) * f1 (f5Add n h1 y)) := fun h1 _ => by
        rw [f5Add_comm]
        grind
      rw [intFinSum_congr M hc, intFinSum_mul_left, intFinSum_f5Add_eq n (fun u => f1 u * f1 u) y]
    have hB1 : intFinSum (fun y => intFinSum (fun h1 => b1 y h1 * b1 y h1) M) M = S2 := by
      rw [intFinSum_swap]
      unfold S2
      apply intFinSum_congr M
      intro h1 _
      let g2 := f5Deriv n f2 (f5Scale n 2 h1)
      let g3 := f5Deriv n f3 (f5Scale n 3 h1)
      have hexp : ∀ y, y < M → b1 y h1 * b1 y h1 = intFinSum (fun d => intFinSum (fun h2 =>
          f5Deriv n g2 h2 (f5Add n y d) * f5Deriv n g3 (f5Scale n 2 h2) (f5Add n (f5Add n y d) d)) M) M := by
        intro y _
        unfold b1
        change (intFinSum (fun d => g2 (f5Add n y d) * g3 (f5Add n y (f5Scale n 2 d))) M) * _ = _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d hd
        rw [← intFinSum_mul_left]
        have hsh := intFinSum_f5Add_eq n (fun d2 =>
          (g2 (f5Add n y d) * g3 (f5Add n y (f5Scale n 2 d))) *
          (g2 (f5Add n y d2) * g3 (f5Add n y (f5Scale n 2 d2)))) d
        rw [← hsh]
        apply intFinSum_congr M
        intro h2 _
        unfold f5Deriv
        have e1 : f5Add n y (f5Add n h2 d) = f5Add n (f5Add n y d) h2 := by
          rw [f5Add_comm n h2 d, f5Add_assoc]
        have e2 : f5Add n y (f5Scale n 2 d) = f5Add n (f5Add n y d) d := by
          have hs : f5Scale n 2 d = f5Add n (f5Scale n 1 d) (f5Scale n 1 d) := f5Scale_add_coeff n 1 1 d
          rw [hs, f5Scale_one n d hd, f5Add_assoc]
        have e2' : f5Add n y (f5Scale n 2 (f5Add n h2 d)) = f5Add n (f5Add n (f5Add n y d) d) (f5Scale n 2 h2) := by
          rw [f5Scale_add, f5Add_comm n (f5Scale n 2 h2), ← f5Add_assoc, e2]
        rw [e1, e2, e2']
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsh_y : ∀ d, d < M →
          intFinSum (fun y => intFinSum (fun h2 =>
            f5Deriv n g2 h2 (f5Add n y d) * f5Deriv n g3 (f5Scale n 2 h2) (f5Add n (f5Add n y d) d)) M) M =
          intFinSum (fun z => intFinSum (fun h2 =>
            f5Deriv n g2 h2 z * f5Deriv n g3 (f5Scale n 2 h2) (f5Add n z d)) M) M :=
        fun d _ => intFinSum_f5Add_eq n (fun z => intFinSum (fun h2 =>
          f5Deriv n g2 h2 z * f5Deriv n g3 (f5Scale n 2 h2) (f5Add n z d)) M) d
      rw [intFinSum_congr M hsh_y, intFinSum_swap]
      apply intFinSum_congr M
      intro z _
      exact intFinSum_swap _ M M
    rw [← hS1_rew, hA1, hB1] at hcs
    exact hcs
  have hstep3 : S2 * S2 <= U2_f5 n (fun x => f2 x * f2 x) * ((5 ^ n : Int) * U3_f5 n f3) := by
    let A2 : Nat → Nat → Nat → Int := fun h1 z h2 => f5Deriv n (f5Deriv n f2 (f5Scale n 2 h1)) h2 z
    let B2 : Nat → Nat → Nat → Int := fun h1 z h2 =>
      intFinSum (fun d => f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2) (f5Add n z d)) M
    have hcs := int_cs_lift
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * A2 h1 z h2) M) M)
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M) M)
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * B2 h1 z h2) M) M) M
      (fun h1 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                    int_cs_lift
                      (fun z => intFinSum (fun h2 => A2 h1 z h2 * A2 h1 z h2) M)
                      (fun z => intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M)
                      (fun z => intFinSum (fun h2 => A2 h1 z h2 * B2 h1 z h2) M) M
                      (fun z _ => ⟨intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                   intFinSum_nonneg M (fun _ _ => int_sq_nonneg _),
                                   int_cs_1d (A2 h1 z) (B2 h1 z) M⟩)⟩)
    have hS2_rew : S2 = intFinSum (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * B2 h1 z h2) M) M) M := by
      unfold S2 A2 B2
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro z _
      apply intFinSum_congr M
      intro h2 _
      rw [← intFinSum_mul_left]
    have hA2 : intFinSum (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * A2 h1 z h2) M) M) M =
               U2_f5 n (fun x => f2 x * f2 x) := by
      rw [U2_f5_eq_triple_sum, intFinSum_swap]
      apply intFinSum_congr M
      intro z _
      have hsc := intFinSum_f5Scale_eq 2 (by decide) n
        (fun u => intFinSum (fun h2 => f5Deriv n (f5Deriv n f2 u) h2 z * f5Deriv n (f5Deriv n f2 u) h2 z) M)
      dsimp only [A2]
      rw [hsc]
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro h2 _
      unfold f5Deriv
      grind
    have hB2 : intFinSum (fun h1 => intFinSum (fun z => intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M) M) M =
               (5 ^ n : Int) * U3_f5 n f3 := by
      have hcw : ∀ h1 z h2, h1 < M → z < M → h2 < M →
          B2 h1 z h2 * B2 h1 z h2 = U1_f5 n (f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2)) := by
        intro h1 z h2 _ _ _
        unfold B2 U1_f5
        dsimp only
        have hsh : intFinSum (fun d => f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2) (f5Add n z d)) M =
                   intFinSum (fun y => f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2) y) M := by
          rw [intFinSum_congr M (fun d _ => by rw [f5Add_comm]), intFinSum_f5Add_eq]
        rw [hsh]
      have hM_cast : (M : Int) = (5 ^ n : Int) := by
        show ((5 ^ n : Nat) : Int) = (5 : Int) ^ n
        exact Int.natCast_pow 5 n
      have hpull : ∀ h1, h1 < M →
          intFinSum (fun z => intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M) M =
          (5 ^ n : Int) * intFinSum (fun h2 => U1_f5 n (f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2))) M := by
        intro h1 hh1
        rw [intFinSum_congr M (fun z hz => intFinSum_congr M (fun h2 hh2 => hcw h1 z h2 hh1 hz hh2)),
            intFinSum_const, hM_cast]
      rw [intFinSum_congr M hpull, intFinSum_mul_left]
      congr 1
      have hinner : ∀ h1, h1 < M →
          intFinSum (fun h2 => U1_f5 n (f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) (f5Scale n 2 h2))) M =
          U2_f5 n (f5Deriv n f3 (f5Scale n 3 h1)) := fun h1 _ =>
        intFinSum_f5Scale_eq 2 (by decide) n (fun h2 => U1_f5 n (f5Deriv n (f5Deriv n f3 (f5Scale n 3 h1)) h2))
      rw [intFinSum_congr M hinner]
      exact intFinSum_f5Scale_eq 3 (by decide) n (fun h1 => U2_f5 n (f5Deriv n f3 h1))
    rw [← hS2_rew, hA2, hB2] at hcs
    exact hcs
  have hc1 := int_sq_le_sq (int_sq_nonneg (T4_f5 n f0 f1 f2 f3)) hstep1
  have hre1 : (L2_f5 n f0 * S1) * (L2_f5 n f0 * S1) = (L2_f5 n f0 * L2_f5 n f0) * (S1 * S1) := by grind
  rw [hre1] at hc1
  have hc2 := Int.le_trans hc1 (Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg _))
  have hc3 := int_sq_le_sq (int_sq_nonneg (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3)) hc2
  have hre3 : ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1 * S2)) *
              ((L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f1 * L2_f5 n f1 * S2)) =
              ((L2_f5 n f0) ^ 4 * (L2_f5 n f1) ^ 4) * (S2 * S2) := by grind
  have hT8 : (T4_f5 n f0 f1 f2 f3) ^ 8 =
             (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) *
             ((T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3)) := by grind
  rw [← hT8, hre3] at hc3
  have hnn : 0 <= (L2_f5 n f0) ^ 4 * (L2_f5 n f1) ^ 4 := by
    have p0 : 0 <= (L2_f5 n f0) ^ 4 := by
      have hp : (L2_f5 n f0) ^ 4 = (L2_f5 n f0 * L2_f5 n f0) * (L2_f5 n f0 * L2_f5 n f0) := by grind
      rw [hp]
      exact int_sq_nonneg _
    have p1 : 0 <= (L2_f5 n f1) ^ 4 := by
      have hp : (L2_f5 n f1) ^ 4 = (L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1) := by grind
      rw [hp]
      exact int_sq_nonneg _
    exact Int.mul_nonneg p0 p1
  have hfin := Int.le_trans hc3 (Int.mul_le_mul_of_nonneg_left hstep3 hnn)
  have hre4 : (L2_f5 n f0) ^ 4 * (L2_f5 n f1) ^ 4 * (U2_f5 n (fun x => f2 x * f2 x) * ((5 ^ n : Int) * U3_f5 n f3)) =
              (5 ^ n : Int) * (L2_f5 n f0) ^ 4 * (L2_f5 n f1) ^ 4 * U2_f5 n (fun x => f2 x * f2 x) * U3_f5 n f3 := by grind
  rw [hre4] at hfin
  exact hfin

/-- Exact sharpness check: `f5_4ap_gvn_exact_boundfree` attains exact equality on every constant function `f_j ≡ c`. -/
theorem f5_4ap_gvn_exact_const_eq (n : Nat) (c : Int) :
    (T4_f5 n (fun _ => c) (fun _ => c) (fun _ => c) (fun _ => c)) ^ 8 =
      (5 ^ n : Int) * (L2_f5 n (fun _ => c)) ^ 4 * (L2_f5 n (fun _ => c)) ^ 4 *
        U2_f5 n (fun _ => c * c) * U3_f5 n (fun _ => c) := by
  have hM : ((5 ^ n : Nat) : Int) = (5 : Int) ^ n := Int.natCast_pow 5 n
  have hT : T4_f5 n (fun _ => c) (fun _ => c) (fun _ => c) (fun _ => c) =
            (5 ^ n : Int) * ((5 ^ n : Int) * (c * c * c * c)) := by
    unfold T4_f5
    simp only [intFinSum_const, hM]
  have hL : L2_f5 n (fun _ => c) = (5 ^ n : Int) * (c * c) := by
    unfold L2_f5
    simp only [intFinSum_const, hM]
  have hU2 : U2_f5 n (fun _ => c * c) =
             (5 ^ n : Int) * (((5 ^ n : Int) * ((c * c) * (c * c))) * ((5 ^ n : Int) * ((c * c) * (c * c)))) := by
    unfold U2_f5 U1_f5 f5Deriv
    simp only [intFinSum_const, hM]
  have hU3 : U3_f5 n (fun _ => c) =
             (5 ^ n : Int) * ((5 ^ n : Int) * (((5 ^ n : Int) * ((c * c) * (c * c))) * ((5 ^ n : Int) * ((c * c) * (c * c))))) := by
    unfold U3_f5 U2_f5 U1_f5 f5Deriv
    simp only [intFinSum_const, hM]
  rw [hT, hL, hU2, hU3]
  grind

/-- Exact unbounded-majorant 4-AP `U^3` Generalized von Neumann inequality on `F_5^n`:
    holds for any nonnegative majorant `nu >= 0` dominating `|f0|, |f1|, |f2| <= nu` without `||nu||_∞`
    (retaining exact dependence on `L2(nu)` and `U2(nu^2)`). -/
theorem f5_4ap_gvn_unbounded_majorant (n : Nat) (nu f0 f1 f2 f3 : Nat → Int)
    (hnu : ∀ x, x < 5 ^ n → 0 <= nu x)
    (h0 : ∀ x, x < 5 ^ n → -nu x <= f0 x ∧ f0 x <= nu x)
    (h1 : ∀ x, x < 5 ^ n → -nu x <= f1 x ∧ f1 x <= nu x)
    (h2 : ∀ x, x < 5 ^ n → -nu x <= f2 x ∧ f2 x <= nu x) :
    (T4_f5 n f0 f1 f2 f3) ^ 8 <=
      (5 ^ n : Int) * (L2_f5 n nu) ^ 8 * U2_f5 n (fun x => nu x * nu x) * U3_f5 n f3 := by
  have _ := hnu
  have hex := f5_4ap_gvn_exact_boundfree n f0 f1 f2 f3
  have hL0 : L2_f5 n f0 <= L2_f5 n nu := intFinSum_mono (5 ^ n) (fun x hx => int_sq_le_sq_abs (h0 x hx).1 (h0 x hx).2)
  have hL1 : L2_f5 n f1 <= L2_f5 n nu := intFinSum_mono (5 ^ n) (fun x hx => int_sq_le_sq_abs (h1 x hx).1 (h1 x hx).2)
  have hU2 : U2_f5 n (fun x => f2 x * f2 x) <= U2_f5 n (fun x => nu x * nu x) := by
    rw [U2_f5_eq_triple_sum, U2_f5_eq_triple_sum]
    apply intFinSum_mono (5 ^ n)
    intro z hz
    apply intFinSum_mono (5 ^ n)
    intro h1' _
    apply intFinSum_mono (5 ^ n)
    intro h2' _
    unfold f5Deriv
    have sq_le : ∀ y, y < 5 ^ n → 0 <= f2 y * f2 y ∧ f2 y * f2 y <= nu y * nu y :=
      fun y hy => ⟨int_sq_nonneg _, int_sq_le_sq_abs (h2 y hy).1 (h2 y hy).2⟩
    have p1 := sq_le z hz
    have p2 := sq_le (f5Add n z h1') (f5Add_lt n _ _)
    have p3 := sq_le (f5Add n z h2') (f5Add_lt n _ _)
    have p4 := sq_le (f5Add n (f5Add n z h2') h1') (f5Add_lt n _ _)
    have m1 := Int.mul_le_mul p1.2 p2.2 p2.1 (Int.le_trans p1.1 p1.2)
    have m2 := Int.mul_le_mul p3.2 p4.2 p4.1 (Int.le_trans p3.1 p3.2)
    exact Int.mul_le_mul m1 m2 (Int.mul_nonneg p3.1 p4.1)
      (Int.mul_nonneg (Int.le_trans p1.1 p1.2) (Int.le_trans p2.1 p2.2))
  have hpow4 : ∀ a b : Int, 0 <= a → a <= b → a ^ 4 <= b ^ 4 := by
    intro a b ha hab
    have h2' := int_sq_le_sq ha hab
    have h4' := int_sq_le_sq (int_sq_nonneg a) h2'
    have ha4 : a ^ 4 = (a * a) * (a * a) := by grind
    have hb4 : b ^ 4 = (b * b) * (b * b) := by grind
    rw [ha4, hb4]
    exact h4'
  have hL0_nn : 0 <= L2_f5 n f0 := intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _)
  have hL1_nn : 0 <= L2_f5 n f1 := intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _)
  have hU2_nn : 0 <= U2_f5 n (fun x => f2 x * f2 x) := intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _)
  have hU3_nn : 0 <= U3_f5 n f3 := intFinSum_nonneg _ (fun _ _ => intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _))
  have hM_nn : (0 : Int) <= (5 ^ n : Int) := Int.pow_nonneg (by omega)
  have q0 := hpow4 _ _ hL0_nn hL0
  have q1 := hpow4 _ _ hL1_nn hL1
  have p1_nn : 0 <= (L2_f5 n f1) ^ 4 := by
    have hp : (L2_f5 n f1) ^ 4 = (L2_f5 n f1 * L2_f5 n f1) * (L2_f5 n f1 * L2_f5 n f1) := by grind
    rw [hp]
    exact int_sq_nonneg _
  have pnu_nn : 0 <= (L2_f5 n nu) ^ 4 := by
    have hp : (L2_f5 n nu) ^ 4 = (L2_f5 n nu * L2_f5 n nu) * (L2_f5 n nu * L2_f5 n nu) := by grind
    rw [hp]
    exact int_sq_nonneg _
  have s1 := Int.mul_le_mul_of_nonneg_left q0 hM_nn
  have s2 := Int.mul_le_mul s1 q1 p1_nn (Int.mul_nonneg hM_nn pnu_nn)
  have s3 := Int.mul_le_mul s2 hU2 hU2_nn (Int.mul_nonneg (Int.mul_nonneg hM_nn pnu_nn) pnu_nn)
  have s4 := Int.mul_le_mul_of_nonneg_right s3 hU3_nn
  have hre : (5 ^ n : Int) * (L2_f5 n nu) ^ 4 * (L2_f5 n nu) ^ 4 = (5 ^ n : Int) * (L2_f5 n nu) ^ 8 := by grind
  rw [hre] at s4
  exact Int.le_trans hex s4

/-- Non-vacuity witness for `f5_4ap_gvn_unbounded_majorant` with a non-constant, growing majorant `nu(x) = x + 1`. -/
theorem nonvacuity_f5_4ap_gvn_unbounded_majorant (n : Nat) :
    ∃ (nu f0 f1 f2 f3 : Nat → Int),
      (∀ x, x < 5 ^ n → 0 <= nu x) ∧
      (∀ x, x < 5 ^ n → -nu x <= f0 x ∧ f0 x <= nu x) ∧
      (∀ x, x < 5 ^ n → -nu x <= f1 x ∧ f1 x <= nu x) ∧
      (∀ x, x < 5 ^ n → -nu x <= f2 x ∧ f2 x <= nu x) ∧
      (T4_f5 n f0 f1 f2 f3) ^ 8 <=
        (5 ^ n : Int) * (L2_f5 n nu) ^ 8 * U2_f5 n (fun x => nu x * nu x) * U3_f5 n f3 := by
  let nu : Nat → Int := fun x => (x : Int) + 1
  have hnu : ∀ x, x < 5 ^ n → 0 <= nu x := fun x _ => by unfold nu; omega
  have hdom : ∀ x, x < 5 ^ n → -nu x <= nu x ∧ nu x <= nu x := fun x _ => by unfold nu; omega
  exact ⟨nu, nu, nu, nu, fun _ => 1, hnu, hdom, hdom, hdom,
         f5_4ap_gvn_unbounded_majorant n nu nu nu nu (fun _ => 1) hnu hdom hdom hdom⟩

/-! ### Part 3: Majorant-Weighted Rényi-2 / Chi-Square Entropic Sifting on `F_5^n` -/

/-- Exact pattern dual for any 4-term linear pattern `(0, c1, c2, c3)` on `F_5^n`
    (covering both 4-AP `(1, 2, 3)` and skewed `(1, 2, 4)` patterns). -/
def patternDual5 (n c1 c2 c3 : Nat) (Aw : Nat → Int) (x : Nat) : Int :=
  intFinSum (fun d => Aw (f5Add n x (f5Scale n c1 d)) *
                      Aw (f5Add n x (f5Scale n c2 d)) *
                      Aw (f5Add n x (f5Scale n c3 d))) (5 ^ n)

/-- Exact non-negativity of the cleared-denominator weighted discrete variance / chi-square
    (Rényi-2) divergence numerator:
    `0 <= (∑_x nu x) * (∑_x nu x * D x^2) - (∑_x nu x * D x)^2`. -/
theorem discrete_renyi2_divergence_nonneg (M : Nat) (nu D : Nat → Int) (hnu : ∀ x, x < M → 0 <= nu x) :
    0 <= intFinSum nu M * intFinSum (fun x => nu x * (D x * D x)) M -
         (intFinSum (fun x => nu x * D x) M) * (intFinSum (fun x => nu x * D x) M) := by
  have h := int_weighted_cs_1d nu D M hnu
  omega

/-- Majorant-weighted Rényi-2 / chi-square entropic sifting inequality for arbitrary 4-term patterns
    `(0, c1, c2, c3)` on `F_5^n`: for any nonnegative majorant `nu` and weighted subset `0 <= Aw x <= nu x`,
    `(SA * SD - W * Tpat)^2 <= SA * (W - SA) * (W * ED - SD^2)`. -/
theorem majorant_renyi2_entropic_sifting (n c1 c2 c3 : Nat) (nu Aw : Nat → Int)
    (hAw_nn : ∀ x, x < 5 ^ n → 0 <= Aw x)
    (hAw_le : ∀ x, x < 5 ^ n → Aw x <= nu x) :
    let M := 5 ^ n
    let D := patternDual5 n c1 c2 c3 Aw
    let W := intFinSum nu M
    let SA := intFinSum Aw M
    let Tpat := intFinSum (fun x => Aw x * D x) M
    let SD := intFinSum (fun x => nu x * D x) M
    let ED := intFinSum (fun x => nu x * (D x * D x)) M
    (SA * SD - W * Tpat) * (SA * SD - W * Tpat) <= SA * (W - SA) * (W * ED - SD * SD) := by
  dsimp only
  let M := 5 ^ n
  let D := patternDual5 n c1 c2 c3 Aw
  let W := intFinSum nu M
  let SA := intFinSum Aw M
  let Tpat := intFinSum (fun x => Aw x * D x) M
  let SD := intFinSum (fun x => nu x * D x) M
  let ED := intFinSum (fun x => nu x * (D x * D x)) M
  let comp : Nat → Int := fun x => nu x - Aw x
  have hcomp_nn : ∀ x, x < M → 0 <= comp x := fun x hx => by
    unfold comp
    have := hAw_le x hx
    omega
  have hcs1 := int_weighted_cs_1d Aw D M hAw_nn
  have hcs2 := int_weighted_cs_1d comp D M hcomp_nn
  have hcomp_sum : intFinSum comp M = W - SA := by
    unfold comp W SA
    exact intFinSum_sub nu Aw M
  have hcomp_D : intFinSum (fun x => comp x * D x) M = SD - Tpat := by
    unfold comp SD Tpat
    rw [← intFinSum_sub]
    apply intFinSum_congr M
    intro x _
    grind
  let E1 := intFinSum (fun x => Aw x * (D x * D x)) M
  let E2 := intFinSum (fun x => comp x * (D x * D x)) M
  have hE_split : E1 + E2 = ED := by
    unfold E1 E2 comp ED
    rw [← intFinSum_add]
    apply intFinSum_congr M
    intro x _
    grind
  rw [hcomp_sum, hcomp_D] at hcs2
  have hSA_nn : 0 <= SA := intFinSum_nonneg M hAw_nn
  have hWSA_nn : 0 <= W - SA := by
    rw [← hcomp_sum]
    exact intFinSum_nonneg M hcomp_nn
  have hW_nn : 0 <= W := by omega
  have m1 : (W * (W - SA)) * (Tpat * Tpat) <= (W * (W - SA)) * (SA * E1) :=
    Int.mul_le_mul_of_nonneg_left hcs1 (Int.mul_nonneg hW_nn hWSA_nn)
  have m2 : (W * SA) * ((SD - Tpat) * (SD - Tpat)) <= (W * SA) * ((W - SA) * E2) :=
    Int.mul_le_mul_of_nonneg_left hcs2 (Int.mul_nonneg hW_nn hSA_nn)
  have hid : (W * (W - SA)) * (Tpat * Tpat) + (W * SA) * ((SD - Tpat) * (SD - Tpat)) - SA * (W - SA) * (SD * SD) =
             (SA * SD - W * Tpat) * (SA * SD - W * Tpat) := by grind
  have hsum : (W * (W - SA)) * (SA * E1) + (W * SA) * ((W - SA) * E2) = SA * (W - SA) * (W * ED) := by
    rw [← hE_split]
    grind
  change (SA * SD - W * Tpat) * (SA * SD - W * Tpat) <= SA * (W - SA) * (W * ED - SD * SD)
  grind

/-- Exact pattern-free entropic divergence lower bound on `F_5^n`:
    for any subset `A ⊆ F_5^n` (`nu ≡ 1`, `Aw = 1_A`) containing no nontrivial `(0, c1, c2, c3)` patterns
    (`Tpat = |A|`),
    `|A|^2 * (∑_x D(x) - 5^n)^2 <= |A| * (5^n - |A|) * (5^n * ∑_x D(x)^2 - (∑_x D(x))^2)`. -/
theorem majorant_pattern_free_entropic_lb (n c1 c2 c3 : Nat) (A : Nat → Bool)
    (hfree : ∀ x d, x < 5 ^ n → d < 5 ^ n →
      A x = true → A (f5Add n x (f5Scale n c1 d)) = true →
      A (f5Add n x (f5Scale n c2 d)) = true → A (f5Add n x (f5Scale n c3 d)) = true → d = 0) :
    let M := 5 ^ n
    let Aw : Nat → Int := fun x => if A x then 1 else 0
    let D := patternDual5 n c1 c2 c3 Aw
    let a := intFinSum Aw M
    let SD := intFinSum D M
    let ED := intFinSum (fun x => D x * D x) M
    (a * a) * ((SD - (M : Int)) * (SD - (M : Int))) <= a * ((M : Int) - a) * ((M : Int) * ED - SD * SD) := by
  dsimp only
  let M := 5 ^ n
  let Aw : Nat → Int := fun x => if A x then 1 else 0
  let nu : Nat → Int := fun _ => 1
  have hs := majorant_renyi2_entropic_sifting n c1 c2 c3 nu Aw
    (fun x _ => by unfold Aw; cases A x <;> simp)
    (fun x _ => by unfold Aw nu; cases A x <;> simp)
  dsimp only at hs
  have hW : intFinSum nu M = (M : Int) := by
    unfold nu
    rw [intFinSum_const]
    omega
  have hSD : intFinSum (fun x => nu x * patternDual5 n c1 c2 c3 Aw x) M = intFinSum (patternDual5 n c1 c2 c3 Aw) M :=
    intFinSum_congr M (fun x _ => by simp [nu])
  have hED : intFinSum (fun x => nu x * (patternDual5 n c1 c2 c3 Aw x * patternDual5 n c1 c2 c3 Aw x)) M =
             intFinSum (fun x => patternDual5 n c1 c2 c3 Aw x * patternDual5 n c1 c2 c3 Aw x) M :=
    intFinSum_congr M (fun x _ => by simp [nu])
  have hT : intFinSum (fun x => Aw x * patternDual5 n c1 c2 c3 Aw x) M = intFinSum Aw M := by
    apply intFinSum_congr M
    intro x hx
    cases hAx : A x
    · simp [Aw, hAx]
    · simp only [Aw, hAx, ite_true, Int.one_mul]
      unfold patternDual5
      have hd : ∀ d, d < M →
          (if A (f5Add n x (f5Scale n c1 d)) then (1 : Int) else 0) *
          (if A (f5Add n x (f5Scale n c2 d)) then (1 : Int) else 0) *
          (if A (f5Add n x (f5Scale n c3 d)) then (1 : Int) else 0) = if d = 0 then 1 else 0 := by
        intro d hd
        by_cases hd0 : d = 0
        · subst hd0
          simp [f5Scale_zero, f5Add_zero_right n x hx, hAx]
        · simp only [hd0, ite_false]
          cases h1 : A (f5Add n x (f5Scale n c1 d))
          · simp
          · cases h2 : A (f5Add n x (f5Scale n c2 d))
            · simp
            · cases h3 : A (f5Add n x (f5Scale n c3 d))
              · simp
              · exact absurd (hfree x d hx hd hAx h1 h2 h3) hd0
      rw [intFinSum_congr M hd]
      exact intFinSum_indicator (fun _ => (1 : Int)) 0 M (Nat.pow_pos (by omega))
  rw [hW, hSD, hED, hT] at hs
  have hre : (intFinSum Aw M * intFinSum (patternDual5 n c1 c2 c3 Aw) M - (M : Int) * intFinSum Aw M) *
             (intFinSum Aw M * intFinSum (patternDual5 n c1 c2 c3 Aw) M - (M : Int) * intFinSum Aw M) =
             (intFinSum Aw M * intFinSum Aw M) *
               ((intFinSum (patternDual5 n c1 c2 c3 Aw) M - (M : Int)) *
                (intFinSum (patternDual5 n c1 c2 c3 Aw) M - (M : Int))) := by grind
  rw [hre] at hs
  exact hs

/-- Non-vacuity and nontrivial tightness witness for `majorant_pattern_free_entropic_lb`:
    on `F_5^1`, the 2-element set `A = {0, 1}` is simultaneously free of nontrivial 4-APs `(1, 2, 3)`
    and skewed 4-term patterns `(1, 2, 4)`, yielding strictly positive matching sides `36 = 36`. -/
theorem nonvacuity_majorant_pattern_free_entropic_lb :
    ∃ A : Nat → Bool,
      (∀ x d, x < 5 ^ 1 → d < 5 ^ 1 →
        A x = true → A (f5Add 1 x (f5Scale 1 1 d)) = true →
        A (f5Add 1 x (f5Scale 1 2 d)) = true → A (f5Add 1 x (f5Scale 1 3 d)) = true → d = 0) ∧
      (∀ x d, x < 5 ^ 1 → d < 5 ^ 1 →
        A x = true → A (f5Add 1 x (f5Scale 1 1 d)) = true →
        A (f5Add 1 x (f5Scale 1 2 d)) = true → A (f5Add 1 x (f5Scale 1 4 d)) = true → d = 0) ∧
      (let Aw : Nat → Int := fun x => if A x then 1 else 0
       let D := patternDual5 1 1 2 3 Aw
       let a := intFinSum Aw (5 ^ 1)
       let SD := intFinSum D (5 ^ 1)
       let ED := intFinSum (fun x => D x * D x) (5 ^ 1)
       (a * a) * ((SD - ((5 ^ 1 : Nat) : Int)) * (SD - ((5 ^ 1 : Nat) : Int))) = 36 ∧
       a * (((5 ^ 1 : Nat) : Int) - a) * (((5 ^ 1 : Nat) : Int) * ED - SD * SD) = 36) := by
  refine ⟨fun x => decide (x < 2), ?_, ?_, ?_⟩
  · intro x d _ hd h0 h1 h2 h3
    simp only [decide_eq_true_eq] at h0
    have hx' : x = 0 ∨ x = 1 := by omega
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hx' with rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [f5Add, f5Scale] at h1 h2 h3)
  · intro x d _ hd h0 h1 h2 h3
    simp only [decide_eq_true_eq] at h0
    have hx' : x = 0 ∨ x = 1 := by omega
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hx' with rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [f5Add, f5Scale] at h1 h2 h3)
  · decide

end Erdos142.MajorantEntropicU3
