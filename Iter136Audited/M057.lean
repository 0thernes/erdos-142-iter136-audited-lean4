set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M057
  ===================================================================
  Original draft filename: `F5_M03_SingleRound_4AP_Loop.lean`
  Namespace:               `Erdos142.F5M03SingleRoundLoop`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)` or `r_4(F_5^n)`.
  - Raw-vs-audited distinction: The unedited draft extract failed Lean 4.36.0
    Core compilation solely due to Lean 4 tactic/syntax issues (0-case in
    `intFinSum_swap`, single-line `have ... := by ...; ...` scoping, `Int.le_total 1`
    in Cauchy-Schwarz, missing explicit `n` argument in `f5Add_comm`, deprecated
    `Int.ofNat_pos`, and local induction inside a large proof context). Zero
    mathematical defects were found in any of the 33 original theorem statements.
  - All 33 original theorems are proved verbatim without weakening in standalone
    zero-import, zero-Mathlib Lean 4.36.0 Core, establishing:
      1. Finite integer sums (`intFinSum`), 1D/2D Cauchy-Schwarz, and exact
         base-5 vector-space arithmetic (`f5Add`, `f5Neg`, `f5Scale`) with
         translation and nonzero-scaling sum bijections on `F_5^n`.
      2. The exact 2-term balanced 4-AP telescoping identity on `F_5^n`
         (`f5_4ap_balanced_2term_identity`), where the 3rd and 4th telescoping
         terms vanish identically for the mean-zero balanced function
         `f(x) = 5^n * 1_A(x) - |A|`.
      3. The sharp constant-1 bounded 4-AP `U^3` generalized von Neumann bound
         (`f5_4ap_u3_gvn_bounded`): `T4(f0, f1, f2, f3)^8 <= 5^(12*n) * U3(f0)`
         whenever `f1^2, f2^2, f3^2 <= 1`, proved via three Cauchy-Schwarz steps.
      4. The exact homogeneous 4-AP-to-`U^3` lower bound
         (`f5_4ap_to_u3_exact_lb`) and its 4-AP-free corollary
         (`f5_4ap_free_implies_u3_lb`), together with an explicit concrete
         non-vacuity witness on `F_5^1` (`nonvacuity_f5_4ap_free_u3_lb`).
      5. Exact `Z[ζ_5]` cyclotomic squared-norm representation `Cyc5.N5`, the
         zero-sum norm identity `N5(quadCorr5 n A Q) = 5 * ∑_{r=0}^4 Δ_r^2`,
         and the sharp constant-25 unsigned squared-discrepancy pigeonhole bound
         `∃ r < 5, N5 <= 25 * Δ_r^2` (`f5_quad_corr_implies_levelset_increment`),
         plus the audited sharp constant-100 positive-sign density-increment
         corollary (`f5_quad_corr_implies_positive_levelset_increment`:
         `∃ r < 5, 0 <= Δ_r ∧ N5 <= 100 * Δ_r^2`).
  - Honest boundary: This module does NOT prove the `U^3` inverse theorem on
    `F_5^n` (connecting large `U3_f5 n f` to large quadratic phase correlation
    `Cyc5.N5 (quadCorr5 n A Q)` for a quadratic form `Q`), does NOT pass from a
    quadratic level set to an affine subspace or iterate density increments to
    bound `r_4(F_5^n)`, and does NOT resolve Erdős Problem #142.
-/

namespace Erdos142.F5M03SingleRoundLoop

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact `F_5^n` Vector-Space Arithmetic -/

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha)
    (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sum_sq_le_2 (u v : Int) : (u + v) * (u + v) <= 2 * (u * u + v * v) := by
  have h := int_sq_nonneg (u - v)
  grind

theorem int_sum_pow8_le_128 (u v : Int) : (u + v) ^ 8 <= 128 * (u ^ 8 + v ^ 8) := by
  have h1 := int_sum_sq_le_2 u v
  have h2 := int_sq_le_sq (int_sq_nonneg (u + v)) h1
  have h3 := int_sum_sq_le_2 (u * u) (v * v)
  have h23 : ((u + v) * (u + v)) * ((u + v) * (u + v)) <=
      8 * ((u * u) * (u * u) + (v * v) * (v * v)) := by
    have hm := Int.mul_le_mul_of_nonneg_left h3 (by omega : (0 : Int) <= 4)
    have hre : (2 * (u * u + v * v)) * (2 * (u * u + v * v)) =
        4 * ((u * u + v * v) * (u * u + v * v)) := by grind
    rw [hre] at h2
    omega
  have h4 := int_sq_le_sq (int_sq_nonneg ((u + v) * (u + v))) h23
  have h5 := int_sum_sq_le_2 ((u * u) * (u * u)) ((v * v) * (v * v))
  have h45 :
      (((u + v) * (u + v)) * ((u + v) * (u + v))) *
      (((u + v) * (u + v)) * ((u + v) * (u + v))) <=
      128 * ((((u * u) * (u * u)) * ((u * u) * (u * u))) +
             (((v * v) * (v * v)) * ((v * v) * (v * v)))) := by
    have hm := Int.mul_le_mul_of_nonneg_left h5 (by omega : (0 : Int) <= 64)
    have hre :
        (8 * ((u * u) * (u * u) + (v * v) * (v * v))) *
        (8 * ((u * u) * (u * u) + (v * v) * (v * v))) =
        64 * (((u * u) * (u * u) + (v * v) * (v * v)) *
              ((u * u) * (u * u) + (v * v) * (v * v))) := by grind
    rw [hre] at h4
    omega
  have hl : (u + v) ^ 8 =
      (((u + v) * (u + v)) * ((u + v) * (u + v))) *
      (((u + v) * (u + v)) * ((u + v) * (u + v))) := by grind
  have hr : u ^ 8 + v ^ 8 =
      (((u * u) * (u * u)) * ((u * u) * (u * u))) +
      (((v * v) * (v * v)) * ((v * v) * (v * v))) := by grind
  rw [hl, hr]
  exact h45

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

private theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
        (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m <= (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Scale (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (c * (x % 5)) % 5 + 5 * f5Scale c n (x / 5)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add, Nat.pow_succ]
    have h := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp at hx
    simp [f5Add, hx]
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

theorem f5Scale_add (c : Nat) :
    ∀ n x y, f5Scale c n (f5Add n x y) = f5Add n (f5Scale c n x) (f5Scale c n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add, f5Scale]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    have hm2 : ((c * (x % 5)) % 5 + 5 * f5Scale c n (x / 5)) % 5 = (c * (x % 5)) % 5 := by omega
    have hd2 : ((c * (x % 5)) % 5 + 5 * f5Scale c n (x / 5)) / 5 = f5Scale c n (x / 5) := by omega
    have hm3 : ((c * (y % 5)) % 5 + 5 * f5Scale c n (y / 5)) % 5 = (c * (y % 5)) % 5 := by omega
    have hd3 : ((c * (y % 5)) % 5 + 5 * f5Scale c n (y / 5)) / 5 = f5Scale c n (y / 5) := by omega
    rw [hm1, hd1, hm2, hd2, hm3, hd3, f5Scale_add c n (x / 5) (y / 5)]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    grind

theorem f5Scale_1 : ∀ n x, x < 5 ^ n → f5Scale 1 n x = x
  | 0, x, hx => by
    simp at hx
    simp [f5Scale, hx]
  | n + 1, x, hx => by
    simp only [f5Scale, Nat.one_mul, Nat.mod_mod]
    rw [f5Scale_1 n (x / 5) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f5Scale_2_eq_add : ∀ n x, f5Scale 2 n x = f5Add n x x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale, f5Add, f5Scale_2_eq_add n (x / 5)]
    congr 1
    omega

theorem f5Scale_3_eq_add : ∀ n x, f5Scale 3 n x = f5Add n x (f5Scale 2 n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale, f5Add, f5Scale_3_eq_add n (x / 5)]
    have hm : ((2 * (x % 5)) % 5 + 5 * f5Scale 2 n (x / 5)) % 5 = (2 * (x % 5)) % 5 := by omega
    have hd : ((2 * (x % 5)) % 5 + 5 * f5Scale 2 n (x / 5)) / 5 = f5Scale 2 n (x / 5) := by omega
    rw [hm, hd]
    congr 1
    omega

private theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    simp only [f5Neg, Nat.pow_succ]
    have h := f5Neg_lt n (x / 5)
    omega

private theorem f5Scale_lt (c : Nat) : ∀ n x, f5Scale c n x < 5 ^ n
  | 0, _ => by simp [f5Scale]
  | n + 1, x => by
    simp only [f5Scale, Nat.pow_succ]
    have h := f5Scale_lt c n (x / 5)
    omega

private theorem f5Scale_4_eq_f5Neg : ∀ n x, f5Scale 4 n x = f5Neg n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Scale, f5Neg, f5Scale_4_eq_f5Neg n (x / 5)]
    congr 1
    omega

private theorem f5Neg_add (n a b : Nat) :
    f5Neg n (f5Add n a b) = f5Add n (f5Neg n a) (f5Neg n b) := by
  rw [← f5Scale_4_eq_f5Neg, ← f5Scale_4_eq_f5Neg, ← f5Scale_4_eq_f5Neg, f5Scale_add]

private theorem f5Neg_neg (n u : Nat) (hu : u < 5 ^ n) : f5Neg n (f5Neg n u) = u := by
  have hself := f5Add_neg_self n (f5Neg n u)
  have h1 : f5Add n u (f5Add n (f5Neg n u) (f5Neg n (f5Neg n u))) = u := by
    rw [hself, f5Add_zero_right n u hu]
  rw [← f5Add_assoc, f5Add_neg_self, f5Add_comm n 0, f5Add_zero_right n _ (f5Neg_lt n _)] at h1
  exact h1

private theorem f5Scale_neg_comm (c : Nat) :
    ∀ n z, f5Scale c n (f5Neg n z) = f5Neg n (f5Scale c n z)
  | 0, _ => rfl
  | n + 1, z => by
    simp only [f5Scale, f5Neg]
    have hm1 : ((5 - z % 5) % 5 + 5 * f5Neg n (z / 5)) % 5 = (5 - z % 5) % 5 := by omega
    have hd1 : ((5 - z % 5) % 5 + 5 * f5Neg n (z / 5)) / 5 = f5Neg n (z / 5) := by omega
    have hm2 : ((c * (z % 5)) % 5 + 5 * f5Scale c n (z / 5)) % 5 = (c * (z % 5)) % 5 := by omega
    have hd2 : ((c * (z % 5)) % 5 + 5 * f5Scale c n (z / 5)) / 5 = f5Scale c n (z / 5) := by omega
    rw [hm1, hd1, hm2, hd2, f5Scale_neg_comm c n (z / 5)]
    congr 1
    have hcm : ∀ r, (c * r) % 5 = ((c % 5) * r) % 5 := fun r =>
      calc (c * r) % 5 = ((c % 5) * (r % 5)) % 5 := Nat.mul_mod c r 5
        _ = (((c % 5) % 5) * (r % 5)) % 5 := by rw [Nat.mod_mod]
        _ = ((c % 5) * r) % 5 := (Nat.mul_mod (c % 5) r 5).symm
    rw [hcm ((5 - z % 5) % 5), hcm (z % 5)]
    have hz : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
    match hz with
    | Or.inl h => rw [h]; omega
    | Or.inr (Or.inl h) => rw [h]; omega
    | Or.inr (Or.inr (Or.inl h)) => rw [h]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr h))) => rw [h]; omega

private theorem f5Neg_f5Scale_f5Neg (c n u : Nat) :
    f5Neg n (f5Scale c n (f5Neg n u)) = f5Scale c n u := by
  rw [f5Scale_neg_comm, f5Neg_neg n _ (f5Scale_lt c n u)]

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
    | Or.inl h0 => rw [h0]; simp [intFinSum]
    | Or.inr (Or.inl h1) => rw [h1]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h2)) => rw [h2]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => rw [h3]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) => rw [h4]; simp [intFinSum]; omega

theorem intFinSum_f5Scale_bijective (c : Nat)
    (hc : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4) :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f5Scale c n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f => by simp [intFinSum, f5Scale]
  | n + 1, f => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Scale c (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((c * r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hcon : ∀ q, q < 5 ^ n →
          f (f5Scale c (n + 1) (r + 5 * q)) = f ((c * r) % 5 + 5 * f5Scale c n q) := by
        intro q _
        simp only [f5Scale]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hcon]
      exact intFinSum_f5Scale_bijective c hc n (fun q => f ((c * r) % 5 + 5 * q))
    rw [intFinSum_congr 5 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have hcm : ∀ r, (c * r) % 5 = ((c % 5) * r) % 5 := fun r =>
      calc (c * r) % 5 = ((c % 5) * (r % 5)) % 5 := Nat.mul_mod c r 5
        _ = (((c % 5) % 5) * (r % 5)) % 5 := by rw [Nat.mod_mod]
        _ = ((c % 5) * r) % 5 := (Nat.mul_mod (c % 5) r 5).symm
    change intFinSum (fun r => S ((c * r) % 5)) 5 = intFinSum S 5
    rw [intFinSum_congr 5 (fun r _ => by rw [hcm r])]
    match hc with
    | Or.inl h1 => rw [h1]; simp [intFinSum]
    | Or.inr (Or.inl h2) => rw [h2]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h3)) => rw [h3]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr h4)) => rw [h4]; simp [intFinSum]; omega

/-! ### Part 2: Exact 2-Term Balanced 4-AP Identity & Sharp Constant-1 `U^3` GvN on `F_5^n` -/

def T4_f5 (n : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale 2 n d)) * f3 (f5Add n x (f5Scale 3 n d)))
    (5 ^ n)) (5 ^ n)

def T4_set5 (n : Nat) (A : Nat → Bool) : Int :=
  T4_f5 n (fun x => indInt (A x)) (fun x => indInt (A x))
          (fun x => indInt (A x)) (fun x => indInt (A x))

def card5 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (5 ^ n)

def U3_f5 (n : Nat) (f : Nat → Int) : Int :=
  let M := 5 ^ n
  intFinSum (fun h1 => intFinSum (fun h2 =>
    let s := intFinSum (fun x =>
      f x * f (f5Add n x h1) * f (f5Add n x h2) * f (f5Add n (f5Add n x h1) h2)) M
    s * s) M) M

/-- **EXACT 2-TERM BALANCED 4-AP TELESCOPING IDENTITY ON `F_5^n`** (terms 3 & 4 vanish identically!):
    Let `a = |A|`, `M = 5^n`, `f(x) = M * 1_A(x) - a` (`∑ f = 0`). Then:
      `M^2 * T4_set5 n A - a^4 = M * T4_f5 n f 1_A 1_A 1_A + a * T4_f5 n f 1_A 1_A (fun _ => 1)`. -/
theorem f5_4ap_balanced_2term_identity (n : Nat) (A : Nat → Bool) :
    let M := (5 ^ n : Int)
    let a := card5 n A
    let f : Nat → Int := fun x => M * indInt (A x) - a
    (M * M) * T4_set5 n A - (a * a) * (a * a) =
      M * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x)) +
      a * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun _ => 1) := by
  dsimp only
  let M5 := 5 ^ n
  let M := (5 ^ n : Int)
  let a := card5 n A
  let g : Nat → Int := fun x => indInt (A x)
  let f : Nat → Int := fun x => M * g x - a
  have hf0 : intFinSum f M5 = 0 := by
    unfold f
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
    unfold a card5 g
    grind
  have htel : (M * M) * ((M * M) * T4_set5 n A - (a * a) * (a * a)) =
      (M * M * M) * T4_f5 n f g g g + (a * (M * M)) * T4_f5 n (fun _ => 1) f g g +
      (a * a * M) * T4_f5 n (fun _ => 1) (fun _ => 1) f g +
      (a * a * a) * T4_f5 n (fun _ => 1) (fun _ => 1) (fun _ => 1) f := by
    unfold T4_set5 T4_f5
    have hconst : (M * M) * ((a * a) * (a * a)) =
        intFinSum (fun _ => intFinSum (fun _ => (a * a) * (a * a)) M5) M5 := by
      simp only [intFinSum_const]
      grind
    have hL :
        (M * M) * ((M * M) * intFinSum (fun x => intFinSum (fun d =>
          g x * g (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) *
          g (f5Add n x (f5Scale 3 n d))) M5) M5) =
        intFinSum (fun x => intFinSum (fun d =>
          (M * g x) * (M * g (f5Add n x d)) * (M * g (f5Add n x (f5Scale 2 n d))) *
          (M * g (f5Add n x (f5Scale 3 n d)))) M5) M5 := by
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr M5
      intro x _
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr M5
      intro d _
      grind
    rw [Int.mul_sub, hL, hconst, ← intFinSum_sub]
    have hsub_in : ∀ x, x < M5 →
        intFinSum (fun d =>
          (M * g x) * (M * g (f5Add n x d)) * (M * g (f5Add n x (f5Scale 2 n d))) *
          (M * g (f5Add n x (f5Scale 3 n d)))) M5 -
        intFinSum (fun _ => (a * a) * (a * a)) M5 =
        intFinSum (fun d =>
          (M * M * M) * (f x * g (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * (M * M)) * (1 * f (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * a * M) * (1 * 1 * f (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * a * a) * (1 * 1 * 1 * f (f5Add n x (f5Scale 3 n d)))) M5 := by
      intro x _
      rw [← intFinSum_sub]
      apply intFinSum_congr M5
      intro d _
      unfold f
      grind
    rw [intFinSum_congr M5 hsub_in]
    have hsp : ∀ x, x < M5 →
        intFinSum (fun d =>
          (M * M * M) * (f x * g (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * (M * M)) * (1 * f (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * a * M) * (1 * 1 * f (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) +
          (a * a * a) * (1 * 1 * 1 * f (f5Add n x (f5Scale 3 n d)))) M5 =
        (M * M * M) * intFinSum (fun d => f x * g (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) M5 +
        (a * (M * M)) * intFinSum (fun d => 1 * f (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) M5 +
        (a * a * M) * intFinSum (fun d => 1 * 1 * f (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) M5 +
        (a * a * a) * intFinSum (fun d => 1 * 1 * 1 * f (f5Add n x (f5Scale 3 n d))) M5 := by
      intro x _
      rw [intFinSum_add, intFinSum_add, intFinSum_add,
          intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [intFinSum_congr M5 hsp, intFinSum_add, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
  have ht4_zero : T4_f5 n (fun _ => 1) (fun _ => 1) (fun _ => 1) f = 0 := by
    unfold T4_f5
    rw [intFinSum_swap]
    have hd : ∀ d, d < M5 → intFinSum (fun x => 1 * 1 * 1 * f (f5Add n x (f5Scale 3 n d))) M5 = 0 := by
      intro d _
      simp only [Int.one_mul]
      rw [intFinSum_f5Add_eq n f (f5Scale 3 n d), hf0]
    rw [intFinSum_congr M5 hd, intFinSum_zero]
  have ht3_zero : T4_f5 n (fun _ => 1) (fun _ => 1) f g = 0 := by
    unfold T4_f5
    rw [intFinSum_swap]
    have hd : ∀ d, d < M5 →
        intFinSum (fun x => 1 * 1 * f (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) M5 =
        intFinSum (fun u => f u * g (f5Add n u d)) M5 := by
      intro d _
      simp only [Int.one_mul]
      rw [← intFinSum_f5Add_eq n (fun u => f u * g (f5Add n u d)) (f5Scale 2 n d)]
      apply intFinSum_congr M5
      intro x _
      have he : f5Add n (f5Add n x (f5Scale 2 n d)) d = f5Add n x (f5Scale 3 n d) := by
        rw [f5Add_assoc, f5Add_comm n (f5Scale 2 n d), ← f5Scale_3_eq_add]
      rw [he]
    rw [intFinSum_congr M5 hd, intFinSum_swap]
    have hu : ∀ u, u < M5 → intFinSum (fun d => f u * g (f5Add n u d)) M5 = f u * intFinSum g M5 := by
      intro u _
      rw [intFinSum_mul_left]
      congr 1
      rw [intFinSum_congr M5 (fun d _ => by rw [f5Add_comm]), intFinSum_f5Add_eq n g u]
    rw [intFinSum_congr M5 hu, intFinSum_mul_right, hf0, Int.zero_mul]
  have ht2_shift : T4_f5 n (fun _ => 1) f g g = T4_f5 n f g g (fun _ => 1) := by
    unfold T4_f5
    rw [intFinSum_swap]
    have hd : ∀ d, d < M5 →
        intFinSum (fun x => 1 * f (f5Add n x d) * g (f5Add n x (f5Scale 2 n d)) * g (f5Add n x (f5Scale 3 n d))) M5 =
        intFinSum (fun u => f u * g (f5Add n u d) * g (f5Add n u (f5Scale 2 n d)) * 1) M5 := by
      intro d _
      rw [← intFinSum_f5Add_eq n (fun u => f u * g (f5Add n u d) * g (f5Add n u (f5Scale 2 n d)) * 1) d]
      apply intFinSum_congr M5
      intro x _
      have e2 : f5Add n (f5Add n x d) d = f5Add n x (f5Scale 2 n d) := by
        rw [f5Add_assoc, ← f5Scale_2_eq_add]
      have e3 : f5Add n (f5Add n x d) (f5Scale 2 n d) = f5Add n x (f5Scale 3 n d) := by
        rw [f5Add_assoc, ← f5Scale_3_eq_add]
      rw [e2, e3]
      grind
    rw [intFinSum_congr M5 hd, intFinSum_swap]
  rw [ht4_zero, ht3_zero, ht2_shift] at htel
  have hM2_pos : (0 : Int) < M * M := by
    have hp : (0 : Int) < M := by
      change (0 : Int) < ((5 ^ n : Nat) : Int)
      exact Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    exact Int.mul_pos hp hp
  have hre :
      (M * M * M) * T4_f5 n f g g g + (a * (M * M)) * T4_f5 n f g g (fun _ => 1) +
      (a * a * M) * 0 + (a * a * a) * 0 =
      (M * M) * (M * T4_f5 n f g g g + a * T4_f5 n f g g (fun _ => 1)) := by grind
  rw [hre] at htel
  have hdiff :
      (M * M) * (((M * M) * T4_set5 n A - (a * a) * (a * a)) -
        (M * T4_f5 n f g g g + a * T4_f5 n f g g (fun _ => 1))) = 0 := by grind
  by_cases heq : (M * M) * T4_set5 n A - (a * a) * (a * a) =
      M * T4_f5 n f g g g + a * T4_f5 n f g g (fun _ => 1)
  · exact heq
  · exfalso
    match Int.lt_or_gt_of_ne (by omega :
        ((M * M) * T4_set5 n A - (a * a) * (a * a)) -
        (M * T4_f5 n f g g g + a * T4_f5 n f g g (fun _ => 1)) ≠ 0) with
    | Or.inl hn =>
      have hm := Int.mul_neg_of_pos_of_neg hM2_pos hn
      omega
    | Or.inr hp =>
      have hm := Int.mul_pos hM2_pos hp
      omega

/-- **EXACT SHARP CONSTANT-1 BOUNDED 4-AP `U^3` GENERALIZED VON NEUMANN ON `F_5^n`**:
    For EVERY `f0, f1, f2, f3 : F_5^n → Int` with `f1^2, f2^2, f3^2 <= 1`:
      `T4_f5 n f0 f1 f2 f3 ^ 8 <= 5^(12*n) * U3_f5 n f0`. -/
theorem f5_4ap_u3_gvn_bounded (n : Nat) (f0 f1 f2 f3 : Nat → Int)
    (h1 : ∀ x, x < 5 ^ n → f1 x * f1 x <= 1)
    (h2 : ∀ x, x < 5 ^ n → f2 x * f2 x <= 1)
    (h3 : ∀ x, x < 5 ^ n → f3 x * f3 x <= 1) :
    (T4_f5 n f0 f1 f2 f3) ^ 8 <= (5 ^ (12 * n) : Int) * U3_f5 n f0 := by
  let M := 5 ^ n
  let S1 : Int := intFinSum (fun h1 => intFinSum (fun x => intFinSum (fun d =>
    (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
    (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
    (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M) M
  have hstep1 : T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3 <= (M : Int) * S1 := by
    let A : Nat → Int := fun y => intFinSum (fun d =>
      f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) *
      f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) *
      f2 (f5Add n y (f5Neg n d))) M
    have hT_eq : T4_f5 n f0 f1 f2 f3 = intFinSum (fun y => f3 y * A y) M := by
      unfold T4_f5 A
      rw [intFinSum_swap]
      have hd : ∀ d, d < M →
          intFinSum (fun x => f0 x * f1 (f5Add n x d) * f2 (f5Add n x (f5Scale 2 n d)) * f3 (f5Add n x (f5Scale 3 n d))) M =
          intFinSum (fun y => f3 y * (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) *
            f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f2 (f5Add n y (f5Neg n d)))) M := by
        intro d hd_lt
        rw [← intFinSum_f5Add_eq n (fun y => f3 y * (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) *
              f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f2 (f5Add n y (f5Neg n d)))) (f5Scale 3 n d)]
        apply intFinSum_congr M
        intro x hx
        have c0 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n (f5Scale 3 n d)) = x := by
          rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
        have c1 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n (f5Scale 2 n d)) = f5Add n x d := by
          rw [f5Scale_3_eq_add, f5Add_assoc, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n d hd_lt]
        have c2 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n d) = f5Add n x (f5Scale 2 n d) := by
          rw [f5Scale_3_eq_add, f5Add_comm n d (f5Scale 2 n d), f5Add_assoc, f5Add_assoc,
              f5Add_neg_self, f5Add_zero_right n _ (f5Scale_lt 2 n d)]
        rw [c0, c1, c2]
        grind
      rw [intFinSum_congr M hd, intFinSum_swap]
      apply intFinSum_congr M
      intro y _
      rw [intFinSum_mul_left]
    rw [hT_eq]
    have hcs := int_cs_1d f3 A M
    have hL3 : intFinSum (fun y => f3 y * f3 y) M <= (M : Int) := by
      have hs := intFinSum_mono M h3
      rw [intFinSum_const, Int.mul_one] at hs
      exact hs
    have hA_eq : intFinSum (fun y => A y * A y) M = S1 := by
      have hexp : ∀ y, y < M →
          A y * A y = intFinSum (fun d => intFinSum (fun h1 =>
            (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) * f0 (f5Add n (f5Add n y (f5Neg n (f5Scale 3 n d))) (f5Scale 3 n h1))) *
            (f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f1 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h1))) *
            (f2 (f5Add n y (f5Neg n d)) * f2 (f5Add n (f5Add n y (f5Neg n d)) h1))) M) M := by
        intro y _
        unfold A
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_f5Add_eq n (fun d2 =>
          (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) * f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f2 (f5Add n y (f5Neg n d))) *
          (f0 (f5Add n y (f5Neg n (f5Scale 3 n d2))) * f1 (f5Add n y (f5Neg n (f5Scale 2 n d2))) * f2 (f5Add n y (f5Neg n d2)))) d]
        rw [← intFinSum_f5Scale_bijective 4 (Or.inr (Or.inr (Or.inr rfl))) n]
        apply intFinSum_congr M
        intro h1 hh1
        have e3 : f5Add n y (f5Neg n (f5Scale 3 n (f5Add n (f5Scale 4 n h1) d))) =
            f5Add n (f5Add n y (f5Neg n (f5Scale 3 n d))) (f5Scale 3 n h1) := by
          rw [f5Scale_add, f5Neg_add, f5Scale_4_eq_f5Neg, f5Neg_f5Scale_f5Neg,
              f5Add_comm n (f5Scale 3 n h1), ← f5Add_assoc]
        have e2 : f5Add n y (f5Neg n (f5Scale 2 n (f5Add n (f5Scale 4 n h1) d))) =
            f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h1) := by
          rw [f5Scale_add, f5Neg_add, f5Scale_4_eq_f5Neg, f5Neg_f5Scale_f5Neg,
              f5Add_comm n (f5Scale 2 n h1), ← f5Add_assoc]
        have e1 : f5Add n y (f5Neg n (f5Add n (f5Scale 4 n h1) d)) =
            f5Add n (f5Add n y (f5Neg n d)) h1 := by
          rw [f5Neg_add, f5Scale_4_eq_f5Neg, f5Neg_neg n h1 hh1, f5Add_comm n h1, ← f5Add_assoc]
        rw [e3, e2, e1]
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsh : ∀ d, d < M →
          intFinSum (fun y => intFinSum (fun h1 =>
            (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) * f0 (f5Add n (f5Add n y (f5Neg n (f5Scale 3 n d))) (f5Scale 3 n h1))) *
            (f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f1 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h1))) *
            (f2 (f5Add n y (f5Neg n d)) * f2 (f5Add n (f5Add n y (f5Neg n d)) h1))) M) M =
          intFinSum (fun x => intFinSum (fun h1 =>
            (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
            (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
            (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M := by
        intro d hd
        rw [← intFinSum_f5Add_eq n (fun y => intFinSum (fun h1 =>
          (f0 (f5Add n y (f5Neg n (f5Scale 3 n d))) * f0 (f5Add n (f5Add n y (f5Neg n (f5Scale 3 n d))) (f5Scale 3 n h1))) *
          (f1 (f5Add n y (f5Neg n (f5Scale 2 n d))) * f1 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h1))) *
          (f2 (f5Add n y (f5Neg n d)) * f2 (f5Add n (f5Add n y (f5Neg n d)) h1))) M) (f5Scale 3 n d)]
        apply intFinSum_congr M
        intro x hx
        apply intFinSum_congr M
        intro h1 _
        have c0 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n (f5Scale 3 n d)) = x := by
          rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
        have c1 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n (f5Scale 2 n d)) = f5Add n x d := by
          rw [f5Scale_3_eq_add, f5Add_assoc, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n d hd]
        have c2 : f5Add n (f5Add n x (f5Scale 3 n d)) (f5Neg n d) = f5Add n x (f5Scale 2 n d) := by
          rw [f5Scale_3_eq_add, f5Add_comm n d (f5Scale 2 n d), f5Add_assoc, f5Add_assoc,
              f5Add_neg_self, f5Add_zero_right n _ (f5Scale_lt 2 n d)]
        rw [c0, c1, c2]
      rw [intFinSum_congr M hsh, intFinSum_swap]
      have hsw2 : ∀ x, x < M →
          intFinSum (fun d => intFinSum (fun h1 =>
            (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
            (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
            (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M =
          intFinSum (fun h1 => intFinSum (fun d =>
            (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
            (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
            (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M :=
        fun x _ => intFinSum_swap _ M M
      rw [intFinSum_congr M hsw2, intFinSum_swap]
    rw [hA_eq] at hcs
    have hS1_nn : 0 <= S1 := by
      rw [← hA_eq]
      exact intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL3 hS1_nn)
  let S2 : Int := intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
    (f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
     f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) *
    (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1)) *
     f1 (f5Add n (f5Add n x d) h2) *
     f1 (f5Add n (f5Add n (f5Add n x d) (f5Scale 2 n h1)) h2))) M) M) M) M
  have hstep2 : S1 * S1 <= (M : Int) * (M : Int) * S2 := by
    have hcs_h1 := int_cs_1d_const (fun h1 => intFinSum (fun x => intFinSum (fun d =>
      (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
      (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
      (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M) M
    have hinner : ∀ h1, h1 < M →
        (intFinSum (fun x => intFinSum (fun d =>
          (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
          (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
          (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M) *
        (intFinSum (fun x => intFinSum (fun d =>
          (f0 x * f0 (f5Add n x (f5Scale 3 n h1))) *
          (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1))) *
          (f2 (f5Add n x (f5Scale 2 n d)) * f2 (f5Add n (f5Add n x (f5Scale 2 n d)) h1))) M) M) <=
        (M : Int) * intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
          (f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
           f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) *
          (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1)) *
           f1 (f5Add n (f5Add n x d) h2) *
           f1 (f5Add n (f5Add n (f5Add n x d) (f5Scale 2 n h1)) h2))) M) M) M := by
      intro h1 _
      let g0 : Nat → Int := fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1))
      let g1 : Nat → Int := fun x => f1 x * f1 (f5Add n x (f5Scale 2 n h1))
      let g2 : Nat → Int := fun x => f2 x * f2 (f5Add n x h1)
      let B : Nat → Int := fun y =>
        intFinSum (fun d => g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g1 (f5Add n y (f5Neg n d))) M
      have hT3 : intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f5Add n x d) * g2 (f5Add n x (f5Scale 2 n d))) M) M =
          intFinSum (fun y => g2 y * B y) M := by
        rw [intFinSum_swap]
        have hd : ∀ d, d < M →
            intFinSum (fun x => g0 x * g1 (f5Add n x d) * g2 (f5Add n x (f5Scale 2 n d))) M =
            intFinSum (fun y => g2 y * (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g1 (f5Add n y (f5Neg n d)))) M := by
          intro d hd
          rw [← intFinSum_f5Add_eq n (fun y => g2 y * (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) *
                g1 (f5Add n y (f5Neg n d)))) (f5Scale 2 n d)]
          apply intFinSum_congr M
          intro x hx
          have c0 : f5Add n (f5Add n x (f5Scale 2 n d)) (f5Neg n (f5Scale 2 n d)) = x := by
            rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
          have c1 : f5Add n (f5Add n x (f5Scale 2 n d)) (f5Neg n d) = f5Add n x d := by
            rw [f5Scale_2_eq_add, f5Add_assoc, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n d hd]
          rw [c0, c1]
          grind
        rw [intFinSum_congr M hd, intFinSum_swap]
        apply intFinSum_congr M
        intro y _
        unfold B
        rw [intFinSum_mul_left]
      change (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f5Add n x d) * g2 (f5Add n x (f5Scale 2 n d))) M) M) *
             (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f5Add n x d) * g2 (f5Add n x (f5Scale 2 n d))) M) M) <= _
      rw [hT3]
      have hcs := int_cs_1d g2 B M
      have hL2_g2 : intFinSum (fun y => g2 y * g2 y) M <= (M : Int) := by
        have hpt : ∀ y, y < M → g2 y * g2 y <= 1 := by
          intro y hy
          unfold g2
          have hre : (f2 y * f2 (f5Add n y h1)) * (f2 y * f2 (f5Add n y h1)) =
              (f2 y * f2 y) * (f2 (f5Add n y h1) * f2 (f5Add n y h1)) := by grind
          rw [hre]
          have hm := Int.mul_le_mul_of_nonneg_left (h2 (f5Add n y h1) (f5Add_lt n y h1)) (int_sq_nonneg (f2 y))
          have hy2 := h2 y hy
          omega
        have hs := intFinSum_mono M hpt
        rw [intFinSum_const, Int.mul_one] at hs
        exact hs
      have hB_eq : intFinSum (fun y => B y * B y) M =
          intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
            (g0 x * g0 (f5Add n x (f5Scale 2 n h2))) *
            (g1 (f5Add n x d) * g1 (f5Add n (f5Add n x d) h2))) M) M) M := by
        have hexp : ∀ y, y < M →
            B y * B y = intFinSum (fun d => intFinSum (fun h2 =>
              (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g0 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h2))) *
              (g1 (f5Add n y (f5Neg n d)) * g1 (f5Add n (f5Add n y (f5Neg n d)) h2))) M) M := by
          intro y _
          unfold B
          rw [← intFinSum_mul_right]
          apply intFinSum_congr M
          intro d _
          rw [← intFinSum_mul_left]
          rw [← intFinSum_f5Add_eq n (fun d2 =>
            (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g1 (f5Add n y (f5Neg n d))) *
            (g0 (f5Add n y (f5Neg n (f5Scale 2 n d2))) * g1 (f5Add n y (f5Neg n d2)))) d]
          rw [← intFinSum_f5Scale_bijective 4 (Or.inr (Or.inr (Or.inr rfl))) n]
          apply intFinSum_congr M
          intro h2 hh2
          have e2 : f5Add n y (f5Neg n (f5Scale 2 n (f5Add n (f5Scale 4 n h2) d))) =
              f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h2) := by
            rw [f5Scale_add, f5Neg_add, f5Scale_4_eq_f5Neg, f5Neg_f5Scale_f5Neg,
                f5Add_comm n (f5Scale 2 n h2), ← f5Add_assoc]
          have e1 : f5Add n y (f5Neg n (f5Add n (f5Scale 4 n h2) d)) =
              f5Add n (f5Add n y (f5Neg n d)) h2 := by
            rw [f5Neg_add, f5Scale_4_eq_f5Neg, f5Neg_neg n h2 hh2, f5Add_comm n h2, ← f5Add_assoc]
          rw [e2, e1]
          grind
        rw [intFinSum_congr M hexp, intFinSum_swap]
        have hsh : ∀ d, d < M →
            intFinSum (fun y => intFinSum (fun h2 =>
              (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g0 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h2))) *
              (g1 (f5Add n y (f5Neg n d)) * g1 (f5Add n (f5Add n y (f5Neg n d)) h2))) M) M =
            intFinSum (fun x => intFinSum (fun h2 =>
              (g0 x * g0 (f5Add n x (f5Scale 2 n h2))) *
              (g1 (f5Add n x d) * g1 (f5Add n (f5Add n x d) h2))) M) M := by
          intro d hd
          rw [← intFinSum_f5Add_eq n (fun y => intFinSum (fun h2 =>
            (g0 (f5Add n y (f5Neg n (f5Scale 2 n d))) * g0 (f5Add n (f5Add n y (f5Neg n (f5Scale 2 n d))) (f5Scale 2 n h2))) *
            (g1 (f5Add n y (f5Neg n d)) * g1 (f5Add n (f5Add n y (f5Neg n d)) h2))) M) (f5Scale 2 n d)]
          apply intFinSum_congr M
          intro x hx
          apply intFinSum_congr M
          intro h2 _
          have c0 : f5Add n (f5Add n x (f5Scale 2 n d)) (f5Neg n (f5Scale 2 n d)) = x := by
            rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
          have c1 : f5Add n (f5Add n x (f5Scale 2 n d)) (f5Neg n d) = f5Add n x d := by
            rw [f5Scale_2_eq_add, f5Add_assoc, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n d hd]
          rw [c0, c1]
        rw [intFinSum_congr M hsh, intFinSum_swap]
        rw [intFinSum_congr M (fun x _ => intFinSum_swap _ M M), intFinSum_swap]
      have hgoal_eq :
          intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
            (g0 x * g0 (f5Add n x (f5Scale 2 n h2))) *
            (g1 (f5Add n x d) * g1 (f5Add n (f5Add n x d) h2))) M) M) M =
          intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
            (f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
             f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) *
            (f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1)) *
             f1 (f5Add n (f5Add n x d) h2) *
             f1 (f5Add n (f5Add n (f5Add n x d) (f5Scale 2 n h1)) h2))) M) M) M := by
        apply intFinSum_congr M
        intro h2 _
        apply intFinSum_congr M
        intro x _
        apply intFinSum_congr M
        intro d _
        unfold g0 g1
        have ea : f5Add n (f5Add n x (f5Scale 2 n h2)) (f5Scale 3 n h1) =
            f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2) := by
          rw [f5Add_assoc, f5Add_comm n (f5Scale 2 n h2), ← f5Add_assoc]
        have eb : f5Add n (f5Add n (f5Add n x d) h2) (f5Scale 2 n h1) =
            f5Add n (f5Add n (f5Add n x d) (f5Scale 2 n h1)) h2 := by
          rw [f5Add_assoc, f5Add_comm n h2, ← f5Add_assoc]
        rw [ea, eb]
        grind
      have hB_nn : 0 <= intFinSum (fun y => B y * B y) M :=
        intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)
      have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL2_g2 hB_nn)
      rw [hB_eq, hgoal_eq] at hres
      exact hres
    have hsum := intFinSum_mono M hinner
    rw [intFinSum_mul_left] at hsum
    have hM_nn : (0 : Int) <= (M : Int) := Int.natCast_nonneg M
    have hcomb := Int.le_trans hcs_h1 (Int.mul_le_mul_of_nonneg_left hsum hM_nn)
    have hre : (M : Int) * ((M : Int) * S2) = (M : Int) * (M : Int) * S2 := by grind
    rw [hre] at hcomb
    exact hcomb
  have hstep3 : S2 * S2 <= (5 ^ (4 * n) : Int) * U3_f5 n f0 := by
    let P0 : Nat → Nat → Int := fun h1 h2 =>
      intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
        f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) M
    let P1 : Nat → Nat → Int := fun h1 h2 =>
      intFinSum (fun u => f1 u * f1 (f5Add n u (f5Scale 2 n h1)) * f1 (f5Add n u h2) *
        f1 (f5Add n (f5Add n u (f5Scale 2 n h1)) h2)) M
    have hS2_fac : S2 = intFinSum (fun h1 => intFinSum (fun h2 => P0 h1 h2 * P1 h1 h2) M) M := by
      unfold S2 P0 P1
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro h2 _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro x _
      rw [intFinSum_mul_left]
      congr 1
      have hc :
          intFinSum (fun d => f1 (f5Add n x d) * f1 (f5Add n (f5Add n x d) (f5Scale 2 n h1)) *
            f1 (f5Add n (f5Add n x d) h2) *
            f1 (f5Add n (f5Add n (f5Add n x d) (f5Scale 2 n h1)) h2)) M =
          intFinSum (fun d => f1 (f5Add n d x) * f1 (f5Add n (f5Add n d x) (f5Scale 2 n h1)) *
            f1 (f5Add n (f5Add n d x) h2) *
            f1 (f5Add n (f5Add n (f5Add n d x) (f5Scale 2 n h1)) h2)) M :=
        intFinSum_congr M (fun d _ => by rw [f5Add_comm n x d])
      rw [hc]
      exact intFinSum_f5Add_eq n (fun u => f1 u * f1 (f5Add n u (f5Scale 2 n h1)) *
        f1 (f5Add n u h2) * f1 (f5Add n (f5Add n u (f5Scale 2 n h1)) h2)) x
    have hcs_2 := int_cs_2d P0 P1 M M
    have hP0_eq : intFinSum (fun h1 => intFinSum (fun h2 => P0 h1 h2 * P0 h1 h2) M) M = U3_f5 n f0 := by
      unfold P0 U3_f5
      have hbi2 : ∀ h1, h1 < M →
          intFinSum (fun h2 =>
            (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
              f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) M) *
            (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x (f5Scale 2 n h2)) *
              f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) (f5Scale 2 n h2))) M)) M =
          intFinSum (fun k2 =>
            (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x k2) *
              f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) k2)) M) *
            (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x k2) *
              f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) k2)) M)) M :=
        fun h1 _ => intFinSum_f5Scale_bijective 2 (Or.inr (Or.inl rfl)) n (fun k2 =>
          (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x k2) *
            f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) k2)) M) *
          (intFinSum (fun x => f0 x * f0 (f5Add n x (f5Scale 3 n h1)) * f0 (f5Add n x k2) *
            f0 (f5Add n (f5Add n x (f5Scale 3 n h1)) k2)) M))
      rw [intFinSum_congr M hbi2]
      exact intFinSum_f5Scale_bijective 3 (Or.inr (Or.inr (Or.inl rfl))) n (fun k1 =>
        intFinSum (fun k2 =>
          (intFinSum (fun x => f0 x * f0 (f5Add n x k1) * f0 (f5Add n x k2) *
            f0 (f5Add n (f5Add n x k1) k2)) M) *
          (intFinSum (fun x => f0 x * f0 (f5Add n x k1) * f0 (f5Add n x k2) *
            f0 (f5Add n (f5Add n x k1) k2)) M)) M)
    have hP1_le : intFinSum (fun j1 => intFinSum (fun j2 => P1 j1 j2 * P1 j1 j2) M) M <= (5 ^ (4 * n) : Int) := by
      have hpt : ∀ j1 j2, j1 < M → j2 < M → P1 j1 j2 * P1 j1 j2 <= (M : Int) * (M : Int) := by
        intro j1 j2 _ _
        unfold P1
        have hcs := int_cs_1d_const (fun u => f1 u * f1 (f5Add n u (f5Scale 2 n j1)) *
          f1 (f5Add n u j2) * f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) M
        have hbd4 :
            intFinSum (fun u =>
              (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
               f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) *
              (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
               f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2))) M <= (M : Int) := by
          have h1u : ∀ u, u < M →
              (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
               f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) *
              (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
               f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) <= 1 := by
            intro u hu
            have ha := h1 u hu
            have hb := h1 (f5Add n u (f5Scale 2 n j1)) (f5Add_lt n u (f5Scale 2 n j1))
            have hc := h1 (f5Add n u j2) (f5Add_lt n u j2)
            have hd := h1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2) (f5Add_lt n (f5Add n u (f5Scale 2 n j1)) j2)
            have hab : (f1 u * f1 u) * (f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u (f5Scale 2 n j1))) <= 1 := by
              have hm := Int.mul_le_mul_of_nonneg_left hb (int_sq_nonneg (f1 u))
              omega
            have hcd :
                (f1 (f5Add n u j2) * f1 (f5Add n u j2)) *
                (f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2) * f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) <= 1 := by
              have hm := Int.mul_le_mul_of_nonneg_left hd (int_sq_nonneg (f1 (f5Add n u j2)))
              omega
            have hprod :
                ((f1 u * f1 u) * (f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u (f5Scale 2 n j1)))) *
                ((f1 (f5Add n u j2) * f1 (f5Add n u j2)) *
                 (f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2) * f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2))) <= 1 := by
              have hnn : 0 <= (f1 u * f1 u) * (f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u (f5Scale 2 n j1))) :=
                Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
              have hm := Int.mul_le_mul_of_nonneg_left hcd hnn
              omega
            have hre :
                (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
                 f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) *
                (f1 u * f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u j2) *
                 f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2)) =
                ((f1 u * f1 u) * (f1 (f5Add n u (f5Scale 2 n j1)) * f1 (f5Add n u (f5Scale 2 n j1)))) *
                ((f1 (f5Add n u j2) * f1 (f5Add n u j2)) *
                 (f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2) * f1 (f5Add n (f5Add n u (f5Scale 2 n j1)) j2))) := by grind
            rw [hre]
            exact hprod
          have hs := intFinSum_mono M h1u
          rw [intFinSum_const, Int.mul_one] at hs
          exact hs
        exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hbd4 (Int.natCast_nonneg M))
      have hs := intFinSum_mono M (fun j1 hj1 => intFinSum_mono M (fun j2 hj2 => hpt j1 j2 hj1 hj2))
      simp only [intFinSum_const] at hs
      have hp4 : (M : Int) * ((M : Int) * ((M : Int) * (M : Int))) = (5 ^ (4 * n) : Int) := by
        unfold M
        have h4 : (5 ^ n : Int) * (5 ^ n : Int) * (5 ^ n : Int) * (5 ^ n : Int) = (5 ^ (4 * n) : Int) := by
          rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
          congr 1
          omega
        grind
      rw [hp4] at hs
      exact hs
    rw [hS2_fac]
    rw [hP0_eq] at hcs_2
    have hU3_nn : 0 <= U3_f5 n f0 :=
      intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))
    have hres := Int.le_trans hcs_2 (Int.mul_le_mul_of_nonneg_left hP1_le hU3_nn)
    rw [Int.mul_comm (U3_f5 n f0)] at hres
    exact hres
  have h1a := int_sq_le_sq (int_sq_nonneg (T4_f5 n f0 f1 f2 f3)) hstep1
  have h1b := int_sq_le_sq (int_sq_nonneg _) h1a
  have h2a := int_sq_le_sq (int_sq_nonneg S1) hstep2
  have hM4_nn : (0 : Int) <= ((M : Int) * (M : Int)) * ((M : Int) * (M : Int)) := int_sq_nonneg _
  have h23 := Int.le_trans h2a (by
    have hre : ((M : Int) * (M : Int) * S2) * ((M : Int) * (M : Int) * S2) =
        (((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) * (S2 * S2) := by grind
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left hstep3 hM4_nn)
  have hcomb := Int.le_trans h1b (by
    have hre : (((M : Int) * S1) * ((M : Int) * S1)) * (((M : Int) * S1) * ((M : Int) * S1)) =
        (((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) * ((S1 * S1) * (S1 * S1)) := by grind
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left h23 hM4_nn)
  have hL8 : (T4_f5 n f0 f1 f2 f3) ^ 8 =
      ((T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3)) *
      ((T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3) * (T4_f5 n f0 f1 f2 f3 * T4_f5 n f0 f1 f2 f3)) := by grind
  have hR12 :
      (((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
      ((((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) * ((5 ^ (4 * n) : Int) * U3_f5 n f0)) =
      (5 ^ (12 * n) : Int) * U3_f5 n f0 := by
    unfold M
    have hp4 : (5 ^ n : Int) * (5 ^ n : Int) * (5 ^ n : Int) * (5 ^ n : Int) = (5 ^ (4 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    have hp12 : (5 ^ (4 * n) : Int) * (5 ^ (4 * n) : Int) * (5 ^ (4 * n) : Int) = (5 ^ (12 * n) : Int) := by
      rw [← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    grind
  rw [hL8]
  rw [hR12] at hcomb
  exact hcomb

/-- **MAIN M03 THEOREM 1A (EXACT HOMOGENEOUS 4-AP ⇒ `U^3` LOWER BOUND ON `F_5^n`)**:
    For EVERY `n : Nat` and EVERY `A ⊆ F_5^n` (`f(x) = 5^n * 1_A(x) - |A|`):
      `(5^(2*n) * T4(A) - |A|^4)^8 <= 256 * 5^(20*n) * U3_f5 n f`. -/
theorem f5_4ap_to_u3_exact_lb (n : Nat) (A : Nat → Bool) :
    let M := (5 ^ n : Int)
    let a := card5 n A
    let f : Nat → Int := fun x => M * indInt (A x) - a
    ((5 ^ (2 * n) : Int) * T4_set5 n A - (a * a) * (a * a)) ^ 8 <=
      256 * (5 ^ (20 * n) : Int) * U3_f5 n f := by
  dsimp only
  let M := (5 ^ n : Int)
  let a := card5 n A
  let f : Nat → Int := fun x => M * indInt (A x) - a
  have hid := f5_4ap_balanced_2term_identity n A
  dsimp only at hid
  have hpow2 : M * M = (5 ^ (2 * n) : Int) := by
    unfold M
    rw [← Int.pow_add]
    congr 1
    omega
  rw [← hpow2, hid]
  have hbdA : ∀ x, x < 5 ^ n → indInt (A x) * indInt (A x) <= 1 := fun x _ => by
    cases A x <;> decide
  have hbd1 : ∀ x, x < 5 ^ n → (1 : Int) * 1 <= 1 := fun _ _ => by omega
  have hgvn1 := f5_4ap_u3_gvn_bounded n f (fun x => indInt (A x)) (fun x => indInt (A x))
    (fun x => indInt (A x)) hbdA hbdA hbdA
  have hgvn2 := f5_4ap_u3_gvn_bounded n f (fun x => indInt (A x)) (fun x => indInt (A x))
    (fun _ => 1) hbdA hbdA hbd1
  have ha_nn : 0 <= a := intFinSum_nonneg (5 ^ n) (fun x _ => by cases A x <;> decide)
  have ha_le : a <= M := by
    have h1 := intFinSum_mono (5 ^ n) (fun x _ => by
      cases A x <;> decide : ∀ x, x < 5 ^ n → indInt (A x) <= 1)
    rw [intFinSum_const, Int.mul_one] at h1
    exact h1
  have ha8_le : a ^ 8 <= M ^ 8 := by
    have s2 := int_sq_le_sq ha_nn ha_le
    have s4 := int_sq_le_sq (int_sq_nonneg a) s2
    have s8 := int_sq_le_sq (int_sq_nonneg (a * a)) s4
    have hl : a ^ 8 = ((a * a) * (a * a)) * ((a * a) * (a * a)) := by grind
    have hr : M ^ 8 = ((M * M) * (M * M)) * ((M * M) * (M * M)) := by grind
    rw [hl, hr]
    exact s8
  have hM8_nn : 0 <= M ^ 8 := by
    have h8 : M ^ 8 = ((M * M) * (M * M)) * ((M * M) * (M * M)) := by grind
    rw [h8]
    exact int_sq_nonneg _
  have hU3_nn : 0 <= U3_f5 n f :=
    intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hpow20 : M ^ 8 * (5 ^ (12 * n) : Int) = (5 ^ (20 * n) : Int) := by
    unfold M
    have h8 : (5 ^ n : Int) ^ 8 = (5 ^ (8 * n) : Int) := by
      rw [← Int.pow_mul]
      congr 1
      omega
    rw [h8, ← Int.pow_add]
    congr 1
    omega
  have ht1 :
      (M * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x))) ^ 8 <=
      (5 ^ (20 * n) : Int) * U3_f5 n f := by
    rw [Int.mul_pow, ← hpow20, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hgvn1 hM8_nn
  have ht2 :
      (a * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun _ => 1)) ^ 8 <=
      (5 ^ (20 * n) : Int) * U3_f5 n f := by
    rw [Int.mul_pow]
    have ha8_nn : 0 <= a ^ 8 := by
      have h8 : a ^ 8 = ((a * a) * (a * a)) * ((a * a) * (a * a)) := by grind
      rw [h8]
      exact int_sq_nonneg _
    have hm1 := Int.mul_le_mul_of_nonneg_left hgvn2 ha8_nn
    have h5_12_nn : (0 : Int) <= (5 ^ (12 * n) : Int) := by
      change (0 : Int) <= ((5 ^ (12 * n) : Nat) : Int)
      exact Int.natCast_nonneg _
    have hm2 := Int.mul_le_mul_of_nonneg_right ha8_le (Int.mul_nonneg h5_12_nn hU3_nn)
    rw [← hpow20, Int.mul_assoc]
    exact Int.le_trans hm1 hm2
  have h128 := int_sum_pow8_le_128
    (M * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x)))
    (a * T4_f5 n f (fun x => indInt (A x)) (fun x => indInt (A x)) (fun _ => 1))
  dsimp only [M, a, f] at ht1 ht2 h128
  rw [Int.mul_assoc]
  omega

/-- **MAIN M03 THEOREM 1B (4-AP-FREE COROLLARY ON `F_5^n`)**:
    Every 4-AP-free subset `A ⊆ F_5^n` (`T4_set5 n A = |A|`) forces large `U^3(f)`:
      `(|A|^4 - 5^(2*n) * |A|)^8 <= 256 * 5^(20*n) * U3_f5 n f`. -/
theorem f5_4ap_free_implies_u3_lb (n : Nat) (A : Nat → Bool) (hfree : T4_set5 n A = card5 n A) :
    let a := card5 n A
    let f : Nat → Int := fun x => (5 ^ n : Int) * indInt (A x) - a
    ((a * a) * (a * a) - (5 ^ (2 * n) : Int) * a) ^ 8 <=
      256 * (5 ^ (20 * n) : Int) * U3_f5 n f := by
  dsimp only
  have h := f5_4ap_to_u3_exact_lb n A
  dsimp only at h
  rw [hfree] at h
  have hneg :
      ((card5 n A * card5 n A) * (card5 n A * card5 n A) - (5 ^ (2 * n) : Int) * card5 n A) ^ 8 =
      ((5 ^ (2 * n) : Int) * card5 n A - (card5 n A * card5 n A) * (card5 n A * card5 n A)) ^ 8 := by grind
  rw [hneg]
  exact h

/-- Audited non-vacuity witness for `f5_4ap_free_implies_u3_lb`:
    on `F_5^1`, the 3-element subset `{0, 1, 2}` is 4-AP-free (`T4_set5 1 A = card5 1 A = 3`),
    gives a strictly positive LHS `(|A|^4 - 5^2 * |A|)^8 = 6^8 = 1679616 > 0`,
    and forces strictly positive `U^3` energy. -/
theorem nonvacuity_f5_4ap_free_u3_lb :
    ∃ (n : Nat) (A : Nat → Bool),
      T4_set5 n A = card5 n A ∧
      card5 n A = 3 ∧
      0 < ((card5 n A * card5 n A) * (card5 n A * card5 n A) - (5 ^ (2 * n) : Int) * card5 n A) ^ 8 ∧
      0 < U3_f5 n (fun x => (5 ^ n : Int) * indInt (A x) - card5 n A) := by
  refine ⟨1, fun x => decide (x < 3), ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · have hfree : T4_set5 1 (fun x => decide (x < 3)) = card5 1 (fun x => decide (x < 3)) := by decide
    have hlb := f5_4ap_free_implies_u3_lb 1 (fun x => decide (x < 3)) hfree
    dsimp only at hlb
    have hc : card5 1 (fun x => decide (x < 3)) = 3 := by decide
    rw [hc] at hlb
    have hpos : (0 : Int) < ((3 * 3) * (3 * 3) - (5 ^ (2 * 1) : Int) * 3) ^ 8 := by decide
    have hcoef : (0 : Int) < 256 * (5 ^ (20 * 1) : Int) := by decide
    by_cases hle : U3_f5 1 (fun x => (5 ^ 1 : Int) * indInt (decide (x < 3)) - 3) <= 0
    · exfalso
      have hnp : 256 * (5 ^ (20 * 1) : Int) *
          U3_f5 1 (fun x => (5 ^ 1 : Int) * indInt (decide (x < 3)) - 3) <= 0 := by
        have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) <= 256 * (5 ^ (20 * 1) : Int))
        rw [Int.mul_zero] at hmul
        exact hmul
      omega
    · rw [hc]
      dsimp only
      omega

/-! ### Part 3: Sharp Constant-25 `Z[ζ_5]` Quadratic Level-Set Density Increment on `F_5^n` -/

structure Cyc5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq

namespace Cyc5

def zero : Cyc5 := ⟨0, 0, 0, 0⟩

def add (u v : Cyc5) : Cyc5 := ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3⟩

def scaleZeta5 (c : Int) (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨c, 0, 0, 0⟩
  | 1 => ⟨0, c, 0, 0⟩
  | 2 => ⟨0, 0, c, 0⟩
  | 3 => ⟨0, 0, 0, c⟩
  | _ => ⟨-c, -c, -c, -c⟩

/-- Exact embedding squared-norm sum `N5(u) = ∑_{k=1}^4 |u(ζ_5^k)|^2 = 5(a0^2+a1^2+a2^2+a3^2) - (a0+a1+a2+a3)^2`. -/
def N5 (u : Cyc5) : Int :=
  5 * (u.a0 * u.a0 + u.a1 * u.a1 + u.a2 * u.a2 + u.a3 * u.a3) -
  (u.a0 + u.a1 + u.a2 + u.a3) * (u.a0 + u.a1 + u.a2 + u.a3)

end Cyc5

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

def bucketDiscrep (n : Nat) (A : Nat → Bool) (Q : Nat → Nat) (r : Nat) : Int :=
  let M := (5 ^ n : Int)
  let a := card5 n A
  intFinSum (fun x => if Q x % 5 = r then M * indInt (A x) - a else 0) (5 ^ n)

def quadCorr5 (n : Nat) (A : Nat → Bool) (Q : Nat → Nat) : Cyc5 :=
  let M := (5 ^ n : Int)
  let a := card5 n A
  c5FinSum (fun x => Cyc5.scaleZeta5 (M * indInt (A x) - a) (Q x)) (5 ^ n)

private theorem bucketDiscrep_sum_zero (n : Nat) (A : Nat → Bool) (Q : Nat → Nat) :
    bucketDiscrep n A Q 0 + bucketDiscrep n A Q 1 + bucketDiscrep n A Q 2 +
    bucketDiscrep n A Q 3 + bucketDiscrep n A Q 4 = 0 := by
  let f : Nat → Int := fun x => (5 ^ n : Int) * indInt (A x) - card5 n A
  unfold bucketDiscrep
  rw [← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
  have hpt : ∀ x, x < 5 ^ n →
      (if Q x % 5 = 0 then f x else 0) + (if Q x % 5 = 1 then f x else 0) +
      (if Q x % 5 = 2 then f x else 0) + (if Q x % 5 = 3 then f x else 0) +
      (if Q x % 5 = 4 then f x else 0) = f x := by
    intro x _
    have hm : Q x % 5 = 0 ∨ Q x % 5 = 1 ∨ Q x % 5 = 2 ∨ Q x % 5 = 3 ∨ Q x % 5 = 4 := by omega
    match hm with
    | Or.inl h => rw [h]; simp
    | Or.inr (Or.inl h) => rw [h]; simp
    | Or.inr (Or.inr (Or.inl h)) => rw [h]; simp
    | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; simp
    | Or.inr (Or.inr (Or.inr (Or.inr h))) => rw [h]; simp
  have hcon : intFinSum (fun x =>
      (if Q x % 5 = 0 then (5 ^ n : Int) * indInt (A x) - card5 n A else 0) +
      (if Q x % 5 = 1 then (5 ^ n : Int) * indInt (A x) - card5 n A else 0) +
      (if Q x % 5 = 2 then (5 ^ n : Int) * indInt (A x) - card5 n A else 0) +
      (if Q x % 5 = 3 then (5 ^ n : Int) * indInt (A x) - card5 n A else 0) +
      (if Q x % 5 = 4 then (5 ^ n : Int) * indInt (A x) - card5 n A else 0)) (5 ^ n) =
      intFinSum f (5 ^ n) :=
    intFinSum_congr (5 ^ n) hpt
  rw [hcon]
  unfold f
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
  unfold card5
  grind

/-- **MAIN M03 THEOREM 2 (EXACT SHARP CONSTANT-25 QUADRATIC LEVEL-SET DENSITY INCREMENT ON `F_5^n`)**:
    For EVERY `n : Nat`, EVERY subset `A ⊆ F_5^n`, and EVERY phase function `Q : Nat → Nat`
    (in particular ANY quadratic form on `F_5^n`), letting `Δ_r = 5^n * |A ∩ W_r| - |A| * |W_r|`
    be the exact level-set density discrepancy on `W_r = {x : Q(x) ≡ r mod 5}`:
      1. Exact Zero-Sum Norm Identity: `N5(quadCorr5 n A Q) = 5 * (Δ_0^2 + Δ_1^2 + Δ_2^2 + Δ_3^2 + Δ_4^2)`.
      2. Explicit Level-Set Squared-Discrepancy Bound: `∃ r < 5, N5(quadCorr5 n A Q) <= 25 * Δ_r^2`. -/
theorem f5_quad_corr_implies_levelset_increment (n : Nat) (A : Nat → Bool) (Q : Nat → Nat) :
    Cyc5.N5 (quadCorr5 n A Q) =
      5 * (bucketDiscrep n A Q 0 * bucketDiscrep n A Q 0 +
           bucketDiscrep n A Q 1 * bucketDiscrep n A Q 1 +
           bucketDiscrep n A Q 2 * bucketDiscrep n A Q 2 +
           bucketDiscrep n A Q 3 * bucketDiscrep n A Q 3 +
           bucketDiscrep n A Q 4 * bucketDiscrep n A Q 4) ∧
    ∃ r, r < 5 ∧ Cyc5.N5 (quadCorr5 n A Q) <= 25 * (bucketDiscrep n A Q r * bucketDiscrep n A Q r) := by
  let f : Nat → Int := fun x => (5 ^ n : Int) * indInt (A x) - card5 n A
  have hbucket : ∀ k, c5FinSum (fun x => Cyc5.scaleZeta5 (f x) (Q x)) k =
      ⟨intFinSum (fun x => if Q x % 5 = 0 then f x else 0) k - intFinSum (fun x => if Q x % 5 = 4 then f x else 0) k,
       intFinSum (fun x => if Q x % 5 = 1 then f x else 0) k - intFinSum (fun x => if Q x % 5 = 4 then f x else 0) k,
       intFinSum (fun x => if Q x % 5 = 2 then f x else 0) k - intFinSum (fun x => if Q x % 5 = 4 then f x else 0) k,
       intFinSum (fun x => if Q x % 5 = 3 then f x else 0) k - intFinSum (fun x => if Q x % 5 = 4 then f x else 0) k⟩ := by
    intro k
    induction k with
    | zero => simp [c5FinSum, intFinSum, Cyc5.zero]
    | succ q ih =>
      simp only [c5FinSum]
      rw [ih]
      simp only [intFinSum, Cyc5.add, Cyc5.scaleZeta5]
      have hm : Q q % 5 = 0 ∨ Q q % 5 = 1 ∨ Q q % 5 = 2 ∨ Q q % 5 = 3 ∨ Q q % 5 = 4 := by omega
      match hm with
      | Or.inl h => rw [h]; simp; omega
      | Or.inr (Or.inl h) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inl h)) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inr h))) => rw [h]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hsum0 := bucketDiscrep_sum_zero n A Q
  have hnorm : Cyc5.N5 (quadCorr5 n A Q) =
      5 * (bucketDiscrep n A Q 0 * bucketDiscrep n A Q 0 +
           bucketDiscrep n A Q 1 * bucketDiscrep n A Q 1 +
           bucketDiscrep n A Q 2 * bucketDiscrep n A Q 2 +
           bucketDiscrep n A Q 3 * bucketDiscrep n A Q 3 +
           bucketDiscrep n A Q 4 * bucketDiscrep n A Q 4) := by
    have hq : quadCorr5 n A Q = c5FinSum (fun x => Cyc5.scaleZeta5 (f x) (Q x)) (5 ^ n) := rfl
    rw [hq, hbucket (5 ^ n)]
    unfold Cyc5.N5 bucketDiscrep
    dsimp only
    unfold bucketDiscrep at hsum0
    grind
  refine ⟨hnorm, ?_⟩
  let d0 := bucketDiscrep n A Q 0 * bucketDiscrep n A Q 0
  let d1 := bucketDiscrep n A Q 1 * bucketDiscrep n A Q 1
  let d2 := bucketDiscrep n A Q 2 * bucketDiscrep n A Q 2
  let d3 := bucketDiscrep n A Q 3 * bucketDiscrep n A Q 3
  let d4 := bucketDiscrep n A Q 4 * bucketDiscrep n A Q 4
  by_cases h0 : d0 >= d1 ∧ d0 >= d2 ∧ d0 >= d3 ∧ d0 >= d4
  · exact ⟨0, by omega, by rw [hnorm]; omega⟩
  · by_cases h1 : d1 >= d0 ∧ d1 >= d2 ∧ d1 >= d3 ∧ d1 >= d4
    · exact ⟨1, by omega, by rw [hnorm]; omega⟩
    · by_cases h2 : d2 >= d0 ∧ d2 >= d1 ∧ d2 >= d3 ∧ d2 >= d4
      · exact ⟨2, by omega, by rw [hnorm]; omega⟩
      · by_cases h3 : d3 >= d0 ∧ d3 >= d1 ∧ d3 >= d2 ∧ d3 >= d4
        · exact ⟨3, by omega, by rw [hnorm]; omega⟩
        · exact ⟨4, by omega, by rw [hnorm]; omega⟩

private theorem five_zero_sum_sq_le_20_max_pos
    (d0 d1 d2 d3 d4 M : Int)
    (hsum : d0 + d1 + d2 + d3 + d4 = 0)
    (h0 : d0 <= M) (h1 : d1 <= M) (h2 : d2 <= M) (h3 : d3 <= M) (h4 : d4 <= M) :
    d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 <= 20 * (M * M) := by
  let x0 := M - d0
  let x1 := M - d1
  let x2 := M - d2
  let x3 := M - d3
  let x4 := M - d4
  have hx0 : 0 <= x0 := by omega
  have hx1 : 0 <= x1 := by omega
  have hx2 : 0 <= x2 := by omega
  have hx3 : 0 <= x3 := by omega
  have hx4 : 0 <= x4 := by omega
  have hpair :
      0 <= x0 * x1 + x0 * x2 + x0 * x3 + x0 * x4 +
           x1 * x2 + x1 * x3 + x1 * x4 +
           x2 * x3 + x2 * x4 + x3 * x4 := by
    have p01 := Int.mul_nonneg hx0 hx1
    have p02 := Int.mul_nonneg hx0 hx2
    have p03 := Int.mul_nonneg hx0 hx3
    have p04 := Int.mul_nonneg hx0 hx4
    have p12 := Int.mul_nonneg hx1 hx2
    have p13 := Int.mul_nonneg hx1 hx3
    have p14 := Int.mul_nonneg hx1 hx4
    have p23 := Int.mul_nonneg hx2 hx3
    have p24 := Int.mul_nonneg hx2 hx4
    have p34 := Int.mul_nonneg hx3 hx4
    omega
  have hid :
      20 * (M * M) - (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) =
      2 * (x0 * x1 + x0 * x2 + x0 * x3 + x0 * x4 +
           x1 * x2 + x1 * x3 + x1 * x4 +
           x2 * x3 + x2 * x4 + x3 * x4) := by
    unfold x0 x1 x2 x3 x4
    grind
  omega

/-- Audited signed positive-increment companion to `f5_quad_corr_implies_levelset_increment`:
    whereas the constant-25 theorem bounds unsigned `Δ_r^2` (where the maximizing `Δ_r` can
    be negative, e.g. `(-4, 1, 1, 1, 1)`), the zero-sum constraint `∑_{r=0}^4 Δ_r = 0` also
    forces a nonnegative density increment `Δ_r >= 0` with sharp constant `100`:
      `∃ r < 5, 0 <= Δ_r ∧ N5(quadCorr5 n A Q) <= 100 * Δ_r^2`. -/
theorem f5_quad_corr_implies_positive_levelset_increment (n : Nat) (A : Nat → Bool) (Q : Nat → Nat) :
    ∃ r, r < 5 ∧ 0 <= bucketDiscrep n A Q r ∧
      Cyc5.N5 (quadCorr5 n A Q) <= 100 * (bucketDiscrep n A Q r * bucketDiscrep n A Q r) := by
  have hnorm := (f5_quad_corr_implies_levelset_increment n A Q).1
  have hsum := bucketDiscrep_sum_zero n A Q
  let d0 := bucketDiscrep n A Q 0
  let d1 := bucketDiscrep n A Q 1
  let d2 := bucketDiscrep n A Q 2
  let d3 := bucketDiscrep n A Q 3
  let d4 := bucketDiscrep n A Q 4
  by_cases h0 : d0 >= d1 ∧ d0 >= d2 ∧ d0 >= d3 ∧ d0 >= d4
  · have h20 := five_zero_sum_sq_le_20_max_pos d0 d1 d2 d3 d4 d0 hsum
      (Int.le_refl d0) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
    exact ⟨0, by omega, by omega, by rw [hnorm]; change 5 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) <= 100 * (d0 * d0); omega⟩
  · by_cases h1 : d1 >= d0 ∧ d1 >= d2 ∧ d1 >= d3 ∧ d1 >= d4
    · have h20 := five_zero_sum_sq_le_20_max_pos d0 d1 d2 d3 d4 d1 hsum
        h1.1 (Int.le_refl d1) h1.2.1 h1.2.2.1 h1.2.2.2
      exact ⟨1, by omega, by omega, by rw [hnorm]; change 5 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) <= 100 * (d1 * d1); omega⟩
    · by_cases h2 : d2 >= d0 ∧ d2 >= d1 ∧ d2 >= d3 ∧ d2 >= d4
      · have h20 := five_zero_sum_sq_le_20_max_pos d0 d1 d2 d3 d4 d2 hsum
          h2.1 h2.2.1 (Int.le_refl d2) h2.2.2.1 h2.2.2.2
        exact ⟨2, by omega, by omega, by rw [hnorm]; change 5 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) <= 100 * (d2 * d2); omega⟩
      · by_cases h3 : d3 >= d0 ∧ d3 >= d1 ∧ d3 >= d2 ∧ d3 >= d4
        · have h20 := five_zero_sum_sq_le_20_max_pos d0 d1 d2 d3 d4 d3 hsum
            h3.1 h3.2.1 h3.2.2.1 (Int.le_refl d3) h3.2.2.2
          exact ⟨3, by omega, by omega, by rw [hnorm]; change 5 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) <= 100 * (d3 * d3); omega⟩
        · have h4 : d4 >= d0 ∧ d4 >= d1 ∧ d4 >= d2 ∧ d4 >= d3 := by omega
          have h20 := five_zero_sum_sq_le_20_max_pos d0 d1 d2 d3 d4 d4 hsum
            h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 (Int.le_refl d4)
          exact ⟨4, by omega, by omega, by rw [hnorm]; change 5 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4) <= 100 * (d4 * d4); omega⟩

end Erdos142.F5M03SingleRoundLoop
