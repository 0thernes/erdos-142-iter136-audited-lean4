set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M046 — Off-Diagonal 4-Set 4-AP Bilinear Decoupling & Dual `L^2`/`L^4` Moment Bounds on `F_5^n`

- **Original atlas filename:** `F5_OffDiagonal_BilinearDecoupling.lean`
- **Namespace:** `Erdos142.F5OffDiagonalB04`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module establishes a
new asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/syntax bugs:
1. `intFinSum_swap` zero-case rewriting (`simp only [intFinSum]` vs `intFinSum_zero`).
2. Single-line `have ... := by ...; ...` semicolon scoping inside `int_sq_nonneg`,
   `int_cs_1d`, `intFinSum_base5_split`, and `intFinSum_f5Add_eq`.
3. `Int.le_total 1 S` boundary case at `S = 1` and un-unfolded `let`-bindings in
   `int_cs_1d`.
4. Unexpanded `intFinSum` in the `t % 5 = 0` branch of `intFinSum_f5Add_eq`.
5. Cast mismatch `((5 ^ n : Nat) : Int)` vs `(5 : Int) ^ n` and `let`-binding
   unfolding in `f5_offdiag_4ap_balanced_decomp`, `f5_offdiag_4ap_l2_variance_amp`,
   and `f5_offdiag_4ap_l4_moment_decoupling`.
6. Double LHS swap instead of swapping LHS and RHS in `dual123_sum_eq_T3` and
   `dual123_inner_A4_eq_T4`.
7. Deprecated `Int.ofNat_nonneg` in `f5_offdiag_4ap_l2_variance_amp`.

No mathematical defects were found in any of the 31 original theorem statements.
All 31 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by two small `F_5^n` scaling helper
lemmas (`f5Scale_lt`, `f5Scale_5_zero`), a mean-zero sanity check for the balanced
indicators (`balanced_indicator_sum_zero`), and a concrete non-vacuity witness
(`nonvacuity_f5_offdiag_4ap_free_l4_lb`) showing that the hypotheses of
`f5_offdiag_4ap_free_l4_lb` are jointly satisfiable with strictly positive `T3_offdiag`
in the off-diagonal setting.

**Exact formal boundary:** For all `n : Nat` and arbitrary indicator sets
`A1, A2, A3, A4 : Nat -> Bool` on `F_5^n` (with `T3_offdiag` and `T4_offdiag`
including degenerate `d = 0` progressions, as is standard in additive combinatorics):
1. Base-5 group arithmetic on `F_5^n` (`f5Add`, `f5Neg`, `f5Sub`, `f5Scale`) and
   exact translation invariance `intFinSum_f5Add_eq`.
2. **Anchor decoupling (`f5_offdiag_4ap_anchor_decoupling`):** isolating `A2` via
   1D Cauchy-Schwarz after shifting `y = x + d`.
3. **Exact 4-term balanced telescoping (`f5_offdiag_4ap_balanced_decomp`):**
   exact algebraic decomposition of `5^(4n) * T4 - |A1||A2||A3||A4| * 5^(2n)` into
   four multilinearity terms using mean-zero balanced functions `5^n * 1_{Ai} - |Ai|`.
4. **Off-diagonal dual `L^2` variance amplification (`f5_offdiag_4ap_l2_variance_amp`):**
   `(|A4| * T3 - 5^n * T4)^2 <= |A4| * (5^n - |A4|) * (5^n * E2(D123) - T3^2)`.
5. **Off-diagonal `L^4`-moment dual decoupling (`f5_offdiag_4ap_l4_moment_decoupling`)**
   with constant `1`, and its `T4 = 0` specialization (`f5_offdiag_4ap_free_l4_lb`)
   when `|A4| > 0` (which is non-vacuous off-diagonally, though impossible on the
   diagonal `A1 = A2 = A3 = A4` due to the `d = 0` contribution).

This module does not establish upper bounds on `||D123||_4`, prove density-increment
theorems or `U^3` inverse theorems for 4-AP-free subsets of `F_5^n`, or resolve
Erdős Problem #142.
-/

namespace Erdos142.F5OffDiagonalB04

/-! ### Part 1: Finite Sums, Cauchy-Schwarz, 4th-Power Hölder & `F_5^n` Group Arithmetic -/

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
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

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

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Scale : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, x => (c * (x % 5)) % 5 + 5 * f5Scale n c (x / 5)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add, Nat.pow_succ]
    have h := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Scale_lt : ∀ n c x, f5Scale n c x < 5 ^ n
  | 0, _, _ => by simp [f5Scale]
  | n + 1, c, x => by
    simp only [f5Scale, Nat.pow_succ]
    have h := f5Scale_lt n c (x / 5)
    omega

theorem f5Scale_5_zero : ∀ n x, f5Scale n 5 x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale, f5Scale_5_zero n (x / 5)]
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f5Add, hx]
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f5Add_zero_right n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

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

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Add_neg_self n (x / 5)]
    omega

theorem f5Scale_one : ∀ n x, x < 5 ^ n → f5Scale n 1 x = x
  | 0, x, hx => by simp at hx; simp [f5Scale, hx]
  | n + 1, x, hx => by
    simp only [f5Scale, Nat.one_mul, Nat.mod_mod]
    rw [f5Scale_one n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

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

theorem f5Neg_eq_scale4 : ∀ n x, f5Neg n x = f5Scale n 4 x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Neg, f5Scale]
    rw [f5Neg_eq_scale4 n (x / 5)]
    congr 1
    have hx : x % 5 < 5 := Nat.mod_lt x (by omega)
    omega

theorem intFinSum_f5Add_eq :
    ∀ n (f : Nat → Int) (t : Nat),
      intFinSum (fun x => f (f5Add n x t)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f, t => by simp [intFinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
        intFinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Add (n + 1) (r + 5 * q) t) =
          f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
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
    | Or.inl h0 => simp [h0, intFinSum]
    | Or.inr (Or.inl h1) => simp [h1, intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h2)) => simp [h2, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => simp [h3, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) => simp [h4, intFinSum]; omega

/-! ### Part 2: Off-Diagonal 4-Set 4-AP Definitions & Theorems 1–4 -/

def setCard5 (n : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun x => indInt (A x)) (5 ^ n)

def T4_fn (n : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale n 2 d)) *
    f3 (f5Add n x (f5Scale n 3 d))) (5 ^ n)) (5 ^ n)

def T4_offdiag (n : Nat) (A1 A2 A3 A4 : Nat → Bool) : Int :=
  T4_fn n (fun x => indInt (A1 x)) (fun x => indInt (A2 x))
          (fun x => indInt (A3 x)) (fun x => indInt (A4 x))

def T3_offdiag (n : Nat) (A1 A2 A3 : Nat → Bool) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    indInt (A1 x) * indInt (A2 (f5Add n x d)) *
    indInt (A3 (f5Add n x (f5Scale n 2 d)))) (5 ^ n)) (5 ^ n)

/-- Off-diagonal 3-set dual
    `D_{123}(x) = #{d < 5^n : x - 3d ∈ A1 ∧ x - 2d ∈ A2 ∧ x - d ∈ A3}`. -/
def dual123 (n : Nat) (A1 A2 A3 : Nat → Bool) (x : Nat) : Int :=
  intFinSum (fun d =>
    indInt (A1 (f5Add n x (f5Scale n 2 d))) *
    indInt (A2 (f5Add n x (f5Scale n 3 d))) *
    indInt (A3 (f5Add n x (f5Scale n 4 d)))) (5 ^ n)

theorem f5Add_scale_cancel (n c1 c2 x d : Nat) (h5 : (c1 + c2) % 5 = 0) (hx : x < 5 ^ n) :
    f5Add n (f5Add n x (f5Scale n c1 d)) (f5Scale n c2 d) = x := by
  rw [f5Add_assoc, ← f5Scale_add_coeff]
  have hz : ∀ k y, f5Scale k (c1 + c2) y = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ q ih =>
      intro y
      simp only [f5Scale]
      rw [ih (y / 5), Nat.mul_zero, Nat.add_zero, Nat.mul_mod, h5]
      simp
  rw [hz n d, f5Add_zero_right n x hx]

/-- Sanity check: the scaled balanced indicator `5^n * 1_A(x) - |A|` sums to `0` over `F_5^n`. -/
theorem balanced_indicator_sum_zero (n : Nat) (A : Nat → Bool) :
    intFinSum (fun x => (5 ^ n : Int) * indInt (A x) - setCard5 n A) (5 ^ n) = 0 := by
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
  unfold setCard5
  have hcast : ((5 ^ n : Nat) : Int) = (5 : Int) ^ n := by simp
  rw [hcast]
  omega

/-- **MAIN THEOREM 1 (OFF-DIAGONAL 1-STEP ANCHOR DECOUPLING ON `F_5^n`)**:
    Isolates the sparse set `A2` completely from `(A1, A3, A4)`. -/
theorem f5_offdiag_4ap_anchor_decoupling (n : Nat) (A1 A2 A3 A4 : Nat → Bool) :
    let M := 5 ^ n
    (T4_offdiag n A1 A2 A3 A4) * (T4_offdiag n A1 A2 A3 A4) <=
      setCard5 n A2 * intFinSum (fun y =>
        let K := intFinSum (fun d =>
          indInt (A1 (f5Sub n y d)) * indInt (A3 (f5Add n y d)) *
          indInt (A4 (f5Add n y (f5Scale n 2 d)))) M
        K * K) M := by
  dsimp only
  let M := 5 ^ n
  let K : Nat → Int := fun y => intFinSum (fun d =>
    indInt (A1 (f5Sub n y d)) * indInt (A3 (f5Add n y d)) *
    indInt (A4 (f5Add n y (f5Scale n 2 d)))) M
  have hT_eq : T4_offdiag n A1 A2 A3 A4 = intFinSum (fun y => indInt (A2 y) * K y) M := by
    unfold T4_offdiag T4_fn
    rw [intFinSum_swap]
    have hd : ∀ d, d < M →
        intFinSum (fun x => indInt (A1 x) * indInt (A2 (f5Add n x d)) *
          indInt (A3 (f5Add n x (f5Scale n 2 d))) *
          indInt (A4 (f5Add n x (f5Scale n 3 d)))) M =
        intFinSum (fun y => indInt (A2 y) *
          (indInt (A1 (f5Sub n y d)) * indInt (A3 (f5Add n y d)) *
           indInt (A4 (f5Add n y (f5Scale n 2 d))))) M := by
      intro d hd_lt
      rw [← intFinSum_f5Add_eq n (fun y => indInt (A2 y) *
            (indInt (A1 (f5Sub n y d)) * indInt (A3 (f5Add n y d)) *
             indInt (A4 (f5Add n y (f5Scale n 2 d))))) d]
      apply intFinSum_congr M
      intro x hx
      have e1 : f5Sub n (f5Add n x d) d = x := by
        unfold f5Sub
        rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
      have e2 : f5Add n (f5Add n x d) d = f5Add n x (f5Scale n 2 d) := by
        rw [f5Add_assoc,
            (by rw [f5Scale_add_coeff n 1 1 d, f5Scale_one n d hd_lt] : f5Scale n 2 d = f5Add n d d)]
      have e3 : f5Add n (f5Add n x d) (f5Scale n 2 d) = f5Add n x (f5Scale n 3 d) := by
        rw [f5Add_assoc,
            (by rw [f5Scale_add_coeff n 1 2 d, f5Scale_one n d hd_lt] :
                f5Scale n 3 d = f5Add n d (f5Scale n 2 d))]
      rw [e1, e2, e3]
      grind
    rw [intFinSum_congr M hd, intFinSum_swap]
    apply intFinSum_congr M
    intro y _
    dsimp only [K]
    rw [intFinSum_mul_left]
  rw [hT_eq]
  have hcs := int_cs_1d (fun y => indInt (A2 y)) K M
  have hA2 : intFinSum (fun y => indInt (A2 y) * indInt (A2 y)) M = setCard5 n A2 := by
    unfold setCard5
    apply intFinSum_congr M
    intro y _
    cases A2 y <;> simp [indInt]
  rw [hA2] at hcs
  exact hcs

/-- **MAIN THEOREM 2 (EXACT 4-TERM ASYMMETRIC BALANCED TELESCOPING DECOMPOSITION)**: -/
theorem f5_offdiag_4ap_balanced_decomp (n : Nat) (A1 A2 A3 A4 : Nat → Bool) :
    let M : Int := (5 ^ n : Int)
    let a1 := setCard5 n A1
    let a2 := setCard5 n A2
    let a3 := setCard5 n A3
    let a4 := setCard5 n A4
    let g1 := fun x => M * indInt (A1 x)
    let g2 := fun x => M * indInt (A2 x)
    let g3 := fun x => M * indInt (A3 x)
    let g4 := fun x => M * indInt (A4 x)
    let c1 := fun _ : Nat => a1
    let c2 := fun _ : Nat => a2
    let c3 := fun _ : Nat => a3
    let f1 := fun x => g1 x - a1
    let f2 := fun x => g2 x - a2
    let f3 := fun x => g3 x - a3
    let f4 := fun x => g4 x - a4
    M ^ 4 * T4_offdiag n A1 A2 A3 A4 - a1 * a2 * a3 * a4 * M ^ 2 =
      T4_fn n f1 g2 g3 g4 + T4_fn n c1 f2 g3 g4 + T4_fn n c1 c2 f3 g4 + T4_fn n c1 c2 c3 f4 := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  let a1 := setCard5 n A1
  let a2 := setCard5 n A2
  let a3 := setCard5 n A3
  let a4 := setCard5 n A4
  let g1 := fun x => M * indInt (A1 x)
  let g2 := fun x => M * indInt (A2 x)
  let g3 := fun x => M * indInt (A3 x)
  let g4 := fun x => M * indInt (A4 x)
  let c1 := fun _ : Nat => a1
  let c2 := fun _ : Nat => a2
  let c3 := fun _ : Nat => a3
  let c4 := fun _ : Nat => a4
  let f1 := fun x => g1 x - a1
  let f2 := fun x => g2 x - a2
  let f3 := fun x => g3 x - a3
  let f4 := fun x => g4 x - a4
  have hcast : ((5 ^ n : Nat) : Int) = M := by simp [M]
  have hl : M ^ 4 * T4_offdiag n A1 A2 A3 A4 = T4_fn n g1 g2 g3 g4 := by
    unfold T4_offdiag T4_fn
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro d _
    dsimp only [g1, g2, g3, g4]
    grind
  have hc : a1 * a2 * a3 * a4 * M ^ 2 = T4_fn n c1 c2 c3 c4 := by
    unfold T4_fn
    dsimp only [c1, c2, c3, c4]
    have h1 : ∀ x, x < 5 ^ n →
        intFinSum (fun _ => a1 * a2 * a3 * a4) (5 ^ n) = M * (a1 * a2 * a3 * a4) := by
      intro x _
      rw [intFinSum_const, hcast]
    rw [intFinSum_congr (5 ^ n) h1, intFinSum_const, hcast]
    grind
  change M ^ 4 * T4_offdiag n A1 A2 A3 A4 - a1 * a2 * a3 * a4 * M ^ 2 =
         T4_fn n f1 g2 g3 g4 + T4_fn n c1 f2 g3 g4 + T4_fn n c1 c2 f3 g4 + T4_fn n c1 c2 c3 f4
  rw [hl, hc]
  unfold T4_fn
  rw [← intFinSum_sub, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [← intFinSum_sub, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
  apply intFinSum_congr (5 ^ n)
  intro d _
  dsimp only [g1, g2, g3, g4, c1, c2, c3, c4, f1, f2, f3, f4]
  grind

theorem dual123_sum_eq_T3 (n : Nat) (A1 A2 A3 : Nat → Bool) :
    intFinSum (dual123 n A1 A2 A3) (5 ^ n) = T3_offdiag n A1 A2 A3 := by
  unfold dual123 T3_offdiag
  rw [intFinSum_swap (fun x d =>
        indInt (A1 (f5Add n x (f5Scale n 2 d))) *
        indInt (A2 (f5Add n x (f5Scale n 3 d))) *
        indInt (A3 (f5Add n x (f5Scale n 4 d)))),
      intFinSum_swap (fun x d =>
        indInt (A1 x) * indInt (A2 (f5Add n x d)) *
        indInt (A3 (f5Add n x (f5Scale n 2 d))))]
  apply intFinSum_congr (5 ^ n)
  intro d hd
  rw [← intFinSum_f5Add_eq n (fun u =>
        indInt (A1 u) * indInt (A2 (f5Add n u d)) *
        indInt (A3 (f5Add n u (f5Scale n 2 d)))) (f5Scale n 2 d)]
  apply intFinSum_congr (5 ^ n)
  intro x _
  have e2 : f5Add n (f5Add n x (f5Scale n 2 d)) d = f5Add n x (f5Scale n 3 d) := by
    rw [f5Add_assoc,
        (by rw [f5Scale_add_coeff n 2 1 d, f5Scale_one n d hd] :
            f5Scale n 3 d = f5Add n (f5Scale n 2 d) d)]
  have e3 : f5Add n (f5Add n x (f5Scale n 2 d)) (f5Scale n 2 d) = f5Add n x (f5Scale n 4 d) := by
    rw [f5Add_assoc,
        (by exact f5Scale_add_coeff n 2 2 d :
            f5Scale n 4 d = f5Add n (f5Scale n 2 d) (f5Scale n 2 d))]
  rw [e2, e3]

theorem dual123_inner_A4_eq_T4 (n : Nat) (A1 A2 A3 A4 : Nat → Bool) :
    intFinSum (fun x => indInt (A4 x) * dual123 n A1 A2 A3 x) (5 ^ n) =
      T4_offdiag n A1 A2 A3 A4 := by
  unfold dual123 T4_offdiag T4_fn
  have h1 : intFinSum (fun x => indInt (A4 x) * intFinSum (fun d =>
              indInt (A1 (f5Add n x (f5Scale n 2 d))) *
              indInt (A2 (f5Add n x (f5Scale n 3 d))) *
              indInt (A3 (f5Add n x (f5Scale n 4 d)))) (5 ^ n)) (5 ^ n) =
            intFinSum (fun d => intFinSum (fun x => indInt (A4 x) *
              (indInt (A1 (f5Add n x (f5Scale n 2 d))) *
               indInt (A2 (f5Add n x (f5Scale n 3 d))) *
               indInt (A3 (f5Add n x (f5Scale n 4 d))))) (5 ^ n)) (5 ^ n) := by
    rw [← intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [← intFinSum_mul_left]
  rw [h1,
      intFinSum_swap (fun x d =>
        indInt (A1 x) * indInt (A2 (f5Add n x d)) *
        indInt (A3 (f5Add n x (f5Scale n 2 d))) *
        indInt (A4 (f5Add n x (f5Scale n 3 d))))]
  apply intFinSum_congr (5 ^ n)
  intro d hd
  rw [← intFinSum_f5Add_eq n (fun u => indInt (A4 u) *
        (indInt (A1 (f5Add n u (f5Scale n 2 d))) *
         indInt (A2 (f5Add n u (f5Scale n 3 d))) *
         indInt (A3 (f5Add n u (f5Scale n 4 d))))) (f5Scale n 3 d)]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  have e1 : f5Add n (f5Add n x (f5Scale n 3 d)) (f5Scale n 2 d) = x :=
    f5Add_scale_cancel n 3 2 x d (by decide) hx
  have e2 : f5Add n (f5Add n x (f5Scale n 3 d)) (f5Scale n 3 d) = f5Add n x d := by
    rw [f5Add_assoc, ← f5Scale_add_coeff]
    have h6 : f5Scale n 6 d = d := by
      rw [f5Scale_add_coeff n 5 1 d, f5Scale_5_zero, f5Scale_one n d hd,
          f5Add_comm, f5Add_zero_right n d hd]
    rw [h6]
  have e3 : f5Add n (f5Add n x (f5Scale n 3 d)) (f5Scale n 4 d) = f5Add n x (f5Scale n 2 d) := by
    rw [f5Add_assoc, ← f5Scale_add_coeff]
    have h7 : f5Scale n 7 d = f5Scale n 2 d := by
      rw [f5Scale_add_coeff n 5 2 d, f5Scale_5_zero, f5Add_comm,
          f5Add_zero_right n (f5Scale n 2 d) (f5Scale_lt n 2 d)]
    rw [h7]
  rw [e1, e2, e3]
  grind

/-- **MAIN THEOREM 3 (EXACT OFF-DIAGONAL `L^2` DUAL VARIANCE AMPLIFICATION)**: -/
theorem f5_offdiag_4ap_l2_variance_amp (n : Nat) (A1 A2 A3 A4 : Nat → Bool) :
    let M : Int := (5 ^ n : Int)
    let a4 := setCard5 n A4
    let D := dual123 n A1 A2 A3
    let T3 := T3_offdiag n A1 A2 A3
    let T4 := T4_offdiag n A1 A2 A3 A4
    let E2 := intFinSum (fun x => D x * D x) (5 ^ n)
    (a4 * T3 - M * T4) * (a4 * T3 - M * T4) <= a4 * (M - a4) * (M * E2 - T3 * T3) := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  let a4 := setCard5 n A4
  let D := dual123 n A1 A2 A3
  let T3 := T3_offdiag n A1 A2 A3
  let T4 := T4_offdiag n A1 A2 A3 A4
  let E2 := intFinSum (fun x => D x * D x) (5 ^ n)
  let E_in  := intFinSum (fun x => if A4 x then D x * D x else 0) (5 ^ n)
  let E_out := intFinSum (fun x => if !A4 x then D x * D x else 0) (5 ^ n)
  have hM_sum : intFinSum (fun _ => (1 : Int)) (5 ^ n) = M := by
    rw [intFinSum_const]
    simp [M]
  have hE : E_in + E_out = E2 := by
    dsimp only [E_in, E_out, E2]
    rw [← intFinSum_add]
    apply intFinSum_congr (5 ^ n)
    intro x _
    cases A4 x <;> simp
  have hcs1 : T4 * T4 <= a4 * E_in := by
    have h1 := int_cs_1d (fun x => indInt (A4 x)) (fun x => if A4 x then D x else 0) (5 ^ n)
    have hL : intFinSum (fun x => indInt (A4 x) * (if A4 x then D x else 0)) (5 ^ n) = T4 := by
      dsimp only [T4, D]
      rw [← dual123_inner_A4_eq_T4 n A1 A2 A3 A4]
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp [indInt]
    have hR1 : intFinSum (fun x => indInt (A4 x) * indInt (A4 x)) (5 ^ n) = a4 := by
      dsimp only [a4]
      unfold setCard5
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp [indInt]
    have hR2 : intFinSum (fun x => (if A4 x then D x else 0) * (if A4 x then D x else 0)) (5 ^ n) = E_in := by
      dsimp only [E_in]
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp
    rw [hL, hR1, hR2] at h1
    exact h1
  have hcs2 : (T3 - T4) * (T3 - T4) <= (M - a4) * E_out := by
    have h1 := int_cs_1d (fun x => indInt (!A4 x)) (fun x => if !A4 x then D x else 0) (5 ^ n)
    have hL : intFinSum (fun x => indInt (!A4 x) * (if !A4 x then D x else 0)) (5 ^ n) = T3 - T4 := by
      dsimp only [T3, T4, D]
      rw [← dual123_sum_eq_T3 n A1 A2 A3, ← dual123_inner_A4_eq_T4 n A1 A2 A3 A4, ← intFinSum_sub]
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp [indInt]
    have hR1 : intFinSum (fun x => indInt (!A4 x) * indInt (!A4 x)) (5 ^ n) = M - a4 := by
      rw [← hM_sum]
      dsimp only [a4]
      unfold setCard5
      rw [← intFinSum_sub]
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp [indInt]
    have hR2 : intFinSum (fun x => (if !A4 x then D x else 0) * (if !A4 x then D x else 0)) (5 ^ n) = E_out := by
      dsimp only [E_out]
      apply intFinSum_congr (5 ^ n)
      intro x _
      cases A4 x <;> simp
    rw [hL, hR1, hR2] at h1
    exact h1
  have ha4_nn : 0 <= a4 := intFinSum_nonneg (5 ^ n) (fun x _ => by cases A4 x <;> simp [indInt])
  have hMa4_nn : 0 <= M - a4 := by
    rw [← hM_sum]
    dsimp only [a4]
    unfold setCard5
    rw [← intFinSum_sub]
    exact intFinSum_nonneg (5 ^ n) (fun x _ => by cases A4 x <;> simp [indInt])
  have hM_nn : 0 <= M := by
    have hcast : M = ((5 ^ n : Nat) : Int) := by simp [M]
    rw [hcast]
    exact Int.natCast_nonneg (5 ^ n)
  have m1 := Int.mul_le_mul_of_nonneg_left hcs1 (Int.mul_nonneg hM_nn hMa4_nn)
  have m2 := Int.mul_le_mul_of_nonneg_left hcs2 (Int.mul_nonneg hM_nn ha4_nn)
  have hid : (M * (M - a4)) * (T4 * T4) + (M * a4) * ((T3 - T4) * (T3 - T4)) - a4 * (M - a4) * (T3 * T3) =
             (a4 * T3 - M * T4) * (a4 * T3 - M * T4) := by grind
  have hsum : (M * (M - a4)) * (a4 * E_in) + (M * a4) * ((M - a4) * E_out) = a4 * (M - a4) * (M * E2) := by
    rw [← hE]
    grind
  change (a4 * T3 - M * T4) * (a4 * T3 - M * T4) <= a4 * (M - a4) * (M * E2 - T3 * T3)
  grind

/-- **MAIN THEOREM 4A (EXACT OFF-DIAGONAL `L^4`-MOMENT DUAL DECOUPLING — SHARP CONSTANT = 1)**:
    `(|A4| * T3(A1, A2, A3) - 5^n * T4(A1, A2, A3, A4))^4 <= |A4|^3 * ∑_{x < 5^n} (5^n * D_{123}(x) - T3)^4`. -/
theorem f5_offdiag_4ap_l4_moment_decoupling (n : Nat) (A1 A2 A3 A4 : Nat → Bool) :
    let M : Int := (5 ^ n : Int)
    let a4 := setCard5 n A4
    let D := dual123 n A1 A2 A3
    let T3 := T3_offdiag n A1 A2 A3
    let T4 := T4_offdiag n A1 A2 A3 A4
    (a4 * T3 - M * T4) ^ 4 <= a4 ^ 3 * intFinSum (fun x => (M * D x - T3) ^ 4) (5 ^ n) := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  let a4 := setCard5 n A4
  let D := dual123 n A1 A2 A3
  let T3 := T3_offdiag n A1 A2 A3
  let T4 := T4_offdiag n A1 A2 A3 A4
  let E : Nat → Int := fun x => M * D x - T3
  have hsum_A4 : intFinSum (fun x => indInt (A4 x) * E x) (5 ^ n) = M * T4 - a4 * T3 := by
    dsimp only [E, T4, D, a4]
    rw [← dual123_inner_A4_eq_T4 n A1 A2 A3 A4]
    have hc : ∀ x, x < 5 ^ n →
        indInt (A4 x) * (M * dual123 n A1 A2 A3 x - T3) =
        M * (indInt (A4 x) * dual123 n A1 A2 A3 x) - indInt (A4 x) * T3 := fun x _ => by grind
    rw [intFinSum_congr (5 ^ n) hc, intFinSum_sub, intFinSum_mul_left, intFinSum_mul_right]
    rfl
  -- Step 1: CS on `∑ 1_{A4}(x) * E(x)`: `(M*T4 - a4*T3)^2 <= a4 * ∑ 1_{A4}(x) * E(x)^2`.
  have h1 := int_cs_1d (fun x => indInt (A4 x)) (fun x => indInt (A4 x) * E x) (5 ^ n)
  have h1L : intFinSum (fun x => indInt (A4 x) * (indInt (A4 x) * E x)) (5 ^ n) = M * T4 - a4 * T3 := by
    rw [← hsum_A4]
    apply intFinSum_congr (5 ^ n)
    intro x _
    cases A4 x <;> simp [indInt]
  have h1A : intFinSum (fun x => indInt (A4 x) * indInt (A4 x)) (5 ^ n) = a4 := by
    dsimp only [a4]
    unfold setCard5
    apply intFinSum_congr (5 ^ n)
    intro x _
    cases A4 x <;> simp [indInt]
  have h1E : intFinSum (fun x => (indInt (A4 x) * E x) * (indInt (A4 x) * E x)) (5 ^ n) =
             intFinSum (fun x => indInt (A4 x) * (E x * E x)) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro x _
    cases A4 x <;> simp [indInt]
  rw [h1L, h1A, h1E] at h1
  -- Step 2: CS on `∑ 1_{A4}(x) * E(x)^2`: `(∑ 1_{A4} E^2)^2 <= a4 * ∑ E^4`.
  have h2 := int_cs_1d (fun x => indInt (A4 x)) (fun x => E x * E x) (5 ^ n)
  rw [h1A] at h2
  have hsq1 := int_sq_le_sq (int_sq_nonneg (M * T4 - a4 * T3)) h1
  have hre1 : (a4 * intFinSum (fun x => indInt (A4 x) * (E x * E x)) (5 ^ n)) *
              (a4 * intFinSum (fun x => indInt (A4 x) * (E x * E x)) (5 ^ n)) =
              (a4 * a4) * (intFinSum (fun x => indInt (A4 x) * (E x * E x)) (5 ^ n) *
                           intFinSum (fun x => indInt (A4 x) * (E x * E x)) (5 ^ n)) := by grind
  rw [hre1] at hsq1
  have hcomb := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg a4))
  have hl4 : (a4 * T3 - M * T4) ^ 4 =
             ((M * T4 - a4 * T3) * (M * T4 - a4 * T3)) *
             ((M * T4 - a4 * T3) * (M * T4 - a4 * T3)) := by grind
  have hr4 : (a4 * a4) * (a4 * intFinSum (fun x => (E x * E x) * (E x * E x)) (5 ^ n)) =
             a4 ^ 3 * intFinSum (fun x => (E x) ^ 4) (5 ^ n) := by
    have hcon : intFinSum (fun x => (E x * E x) * (E x * E x)) (5 ^ n) =
                intFinSum (fun x => (E x) ^ 4) (5 ^ n) :=
      intFinSum_congr (5 ^ n) (fun x _ => by grind)
    rw [hcon]
    grind
  change (a4 * T3 - M * T4) ^ 4 <= a4 ^ 3 * intFinSum (fun x => (E x) ^ 4) (5 ^ n)
  rw [hl4, ← hr4]
  exact hcomb

/-- **MAIN THEOREM 4B (OFF-DIAGONAL / RAINBOW 4-AP-FREE `L^4`-MOMENT LOWER BOUND)**:
    Whenever `T4_offdiag n A1 A2 A3 A4 = 0` and `0 < |A4|`:
      `|A4| * T3(A1, A2, A3)^4 <= ∑_{x < 5^n} (5^n * D_{123}(x) - T3(A1, A2, A3))^4`. -/
theorem f5_offdiag_4ap_free_l4_lb (n : Nat) (A1 A2 A3 A4 : Nat → Bool)
    (hA4 : 0 < setCard5 n A4) (hzero : T4_offdiag n A1 A2 A3 A4 = 0) :
    let M : Int := (5 ^ n : Int)
    let D := dual123 n A1 A2 A3
    let T3 := T3_offdiag n A1 A2 A3
    setCard5 n A4 * T3 ^ 4 <= intFinSum (fun x => (M * D x - T3) ^ 4) (5 ^ n) := by
  dsimp only
  have h := f5_offdiag_4ap_l4_moment_decoupling n A1 A2 A3 A4
  dsimp only at h
  rw [hzero] at h
  have hre : (setCard5 n A4 * T3_offdiag n A1 A2 A3 - (5 ^ n : Int) * 0) ^ 4 =
             (setCard5 n A4 ^ 3) * (setCard5 n A4 * T3_offdiag n A1 A2 A3 ^ 4) := by grind
  rw [hre] at h
  have hpos3 : 0 < setCard5 n A4 ^ 3 := by
    have h1 := Int.mul_pos hA4 hA4
    have h2 := Int.mul_pos h1 hA4
    have hre3 : setCard5 n A4 ^ 3 = setCard5 n A4 * setCard5 n A4 * setCard5 n A4 := by grind
    rw [hre3]
    exact h2
  by_cases hle : setCard5 n A4 * T3_offdiag n A1 A2 A3 ^ 4 <=
                 intFinSum (fun x => ((5 ^ n : Int) * dual123 n A1 A2 A3 x - T3_offdiag n A1 A2 A3) ^ 4) (5 ^ n)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : intFinSum (fun x => ((5 ^ n : Int) * dual123 n A1 A2 A3 x - T3_offdiag n A1 A2 A3) ^ 4) (5 ^ n) <
                  setCard5 n A4 * T3_offdiag n A1 A2 A3 ^ 4)
      hpos3
    omega

/-- Non-vacuity witness for `f5_offdiag_4ap_free_l4_lb`: on `F_5^1`, the off-diagonal
    singletons `A1 = {0}`, `A2 = {1}`, `A3 = {2}`, `A4 = {4}` satisfy `|A4| = 1 > 0`,
    `T4_offdiag = 0` (including `d = 0`), and `T3_offdiag = 1 > 0`. -/
theorem nonvacuity_f5_offdiag_4ap_free_l4_lb :
    ∃ (n : Nat) (A1 A2 A3 A4 : Nat → Bool),
      0 < setCard5 n A4 ∧
      T4_offdiag n A1 A2 A3 A4 = 0 ∧
      0 < T3_offdiag n A1 A2 A3 := by
  refine ⟨1, (· == 0), (· == 1), (· == 2), (· == 4), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end Erdos142.F5OffDiagonalB04
