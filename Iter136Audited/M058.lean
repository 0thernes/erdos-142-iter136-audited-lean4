set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M058 — Balanced 5-AP `U^4` Lower Bound and `Z[ζ_7]` Level-Set Discrepancy on `F_7^n`

- **Original atlas filename:** `F7_M04_SingleRound_5AP_Loop.lean`
- **Namespace:** `Erdos142.F7M04SingleRoundLoop`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module establishes an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to proof-script incompatibilities only: the `intFinSum_swap` base case,
semicolon-chained `have` blocks parsed inside `by` blocks, untyped `Int.le_trans`
metavariables in `int_sum3_pow16_le`, `Int.le_total 1 S` case splits in `int_cs_1d` and
`int_cs_3d`, a redundant `f7Add_comm` rewrite in `f7Neg_neg`, `Nat.mod` arithmetic in
`f7Scale_neg_comm` and `f7Scale_succ_eq_add`, variable shadowing of `h1`/`h2`/`h3` inside
`f7_5ap_u4_gvn_bounded`, `Int.ofNat_pos` vs `Int.natCast_pos`, and missing `Int.natCast_pow`
coercions. Zero mathematical defects were found in any of the 45 original theorem
statements: all 45 original theorems are proved **verbatim without weakening** in
standalone zero-import Lean 4.36.0 Core.

**What IS proved here:**
1. Exact finite signed-sum algebra (`intFinSum`), base-7 digit splitting, 1D and 3D
   integer Cauchy–Schwarz inequalities, the sharp 3-term 16th-power inequality
   `(u + v + w)^16 <= 14348907 * (u^16 + v^16 + w^16)` (`3^15 = 14348907`), and exact
   vector-space arithmetic (`f7Add`, `f7Neg`, `f7Scale`) on `F_7^n` with bijective
   translation and nonzero scalar dilation invariance.
2. **Exact 3-term balanced 5-AP telescoping identity (`f7_5ap_balanced_3term_identity`):**
   for any `n : Nat` and `A : Nat → Bool`, writing `M = 7^n`, `a = card7 n A`,
   `g x = indInt (A x)`, and `f x = M * g x - a`, terms 4 and 5 of the 5-term telescope
   vanish identically and the remaining three terms shift so `f` occupies slot 0:
   `M^3 * T5_set7 n A - a^5 = M^2 * T5_f7 n f g g g g + a * M * T5_f7 n f g g g 1 + a^2 * T5_f7 n f g g 1 1`.
3. **Sharp constant-1 bounded 5-AP `U^4` Generalized von Neumann (`f7_5ap_u4_gvn_bounded`):**
   `(T5_f7 n f0 f1 f2 f3 f4)^16 <= 7^(27*n) * U4_f7 n f0` whenever `f_i(x)^2 <= 1` for
   `i = 1, 2, 3, 4` on `F_7^n`, with exact equality attained at `f_i ≡ 1` for every `n`
   (`nonvacuity_f7_5ap_u4_gvn_bounded`).
4. **Exact homogeneous 5-AP-to-`U^4` lower bound & 5-AP-free corollary
   (`f7_5ap_to_u4_exact_lb`, `f7_5ap_free_implies_u4_lb`):**
   `((7^(3*n) * T5_set7 n A - a^5)^16 <= 43046721 * 7^(59*n) * U4_f7 n f)` (`3^16 = 43046721`),
   and when `T5_set7 n A = card7 n A` (no nontrivial 5-APs in `A`),
   `(a^5 - 7^(3*n) * a)^16 <= 43046721 * 7^(59*n) * U4_f7 n f`, with explicit nontrivial
   non-vacuity verified on `F_7` (`nonvacuity_f7_5ap_free_implies_u4_lb`).
5. **Exact `Z[ζ_7]` cyclotomic embedding-norm identity & level-set discrepancy extraction
   (`f7_cubic_corr_implies_levelset_increment`):** for arbitrary `P : Nat → Nat`,
   `Cyc7.N7 (cubicCorr7 n A P) = 7 * ∑_{r<7} Δ_r^2` and
   `∃ r < 7, Cyc7.N7 (cubicCorr7 n A P) <= 49 * Δ_r^2`. Furthermore, although the original
   prose referred to constant `49` as sharp, using `∑_{r<7} Δ_r = 0` strictly sharpens the
   constant to `42` (`zero_sum7_sq_le_6_max`,
   `f7_cubic_corr_implies_levelset_increment_sharp42`), and `42` is attained exactly at
   `n = 2` (`f7_cubic_corr_constant_42_attained`).

**What is NOT proved:** Despite the legacy atlas filename referencing a single-round loop,
this module does **not** close a full 5-AP density-increment round on `F_7^n`. It proves the
input bridge (5-AP-free ⇒ large `U^4`) and the output bridge (large `Z[ζ_7]` phase
correlation ⇒ large squared level-set discrepancy `Δ_r^2`), but does **not** formalize the
missing `U^4(F_7^n)` inverse theorem (extracting a cubic polynomial phase `P` from large
`U^4`), signed positive density-increment extraction from `Δ_r^2` on an affine subspace of
bounded codimension, multi-round iteration, upper bounds on `r_5(F_7^n)` or integer
`r_5(N)`, or any resolution of Erdős Problem #142.
-/

namespace Erdos142.F7M04SingleRoundLoop

/-! ### Part 1: Finite Sums, Cauchy-Schwarz & Exact `F_7^n` Vector-Space Arithmetic -/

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

theorem intFinSum_base7_split (f : Nat → Int) :
    ∀ m, intFinSum f (7 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_base7_split f m]
    simp only [intFinSum]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1' : 1 + 7 * m = 7 * m + 1 := by omega
    have h2' : 2 + 7 * m = 7 * m + 2 := by omega
    have h3' : 3 + 7 * m = 7 * m + 3 := by omega
    have h4' : 4 + 7 * m = 7 * m + 4 := by omega
    have h5' : 5 + 7 * m = 7 * m + 5 := by omega
    have h6' : 6 + 7 * m = 7 * m + 6 := by omega
    rw [h0, h1', h2', h3', h4', h5', h6']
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

theorem int_sum3_sq_le_3 (u v w : Int) :
    (u + v + w) * (u + v + w) <= 3 * (u * u + v * v + w * w) := by
  have h1 := int_sq_nonneg (u - v)
  have h2 := int_sq_nonneg (v - w)
  have h3 := int_sq_nonneg (w - u)
  grind

theorem int_sum3_pow16_le (u v w : Int) :
    (u + v + w) ^ 16 <= 14348907 * (u ^ 16 + v ^ 16 + w ^ 16) := by
  let s2 := (u + v + w) * (u + v + w)
  let u2 := u * u
  let v2 := v * v
  let w2 := w * w
  let u4 := u2 * u2
  let v4 := v2 * v2
  let w4 := w2 * w2
  let u8 := u4 * u4
  let v8 := v4 * v4
  let w8 := w4 * w4
  have h2 : s2 <= 3 * (u2 + v2 + w2) := int_sum3_sq_le_3 u v w
  have h4 : s2 * s2 <= 27 * (u4 + v4 + w4) := by
    have hsq : s2 * s2 <= (3 * (u2 + v2 + w2)) * (3 * (u2 + v2 + w2)) :=
      int_sq_le_sq (int_sq_nonneg (u + v + w)) h2
    have hs := int_sum3_sq_le_3 u2 v2 w2
    have hre : (3 * (u2 + v2 + w2)) * (3 * (u2 + v2 + w2)) =
               9 * ((u2 + v2 + w2) * (u2 + v2 + w2)) := by grind
    rw [hre] at hsq
    omega
  have h8 : (s2 * s2) * (s2 * s2) <= 2187 * (u8 + v8 + w8) := by
    have hsq := int_sq_le_sq (int_sq_nonneg s2) h4
    have hs := int_sum3_sq_le_3 u4 v4 w4
    have hre : (27 * (u4 + v4 + w4)) * (27 * (u4 + v4 + w4)) =
               729 * ((u4 + v4 + w4) * (u4 + v4 + w4)) := by grind
    rw [hre] at hsq
    omega
  have h16 : ((s2 * s2) * (s2 * s2)) * ((s2 * s2) * (s2 * s2)) <=
      14348907 * (u8 * u8 + v8 * v8 + w8 * w8) := by
    have hsq := int_sq_le_sq (int_sq_nonneg (s2 * s2)) h8
    have hs := int_sum3_sq_le_3 u8 v8 w8
    have hre : (2187 * (u8 + v8 + w8)) * (2187 * (u8 + v8 + w8)) =
               4782969 * ((u8 + v8 + w8) * (u8 + v8 + w8)) := by grind
    rw [hre] at hsq
    omega
  have hl : (u + v + w) ^ 16 = ((s2 * s2) * (s2 * s2)) * ((s2 * s2) * (s2 * s2)) := by
    dsimp only [s2]
    grind
  have hr : u ^ 16 + v ^ 16 + w ^ 16 = u8 * u8 + v8 * v8 + w8 * w8 := by
    dsimp only [u8, v8, w8, u4, v4, w4, u2, v2, w2]
    grind
  rw [hl, hr]
  exact h16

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

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m <= (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

theorem int_cs_3d (a b : Nat → Nat → Nat → Int) (m : Nat) :
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => a i j k * b i j k) m) m) m) *
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => a i j k * b i j k) m) m) m) <=
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => a i j k * a i j k) m) m) m) *
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => b i j k * b i j k) m) m) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => a i j k * b i j k) m) m) m
  let A := intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => a i j k * a i j k) m) m) m
  let B := intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => b i j k * b i j k) m) m) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg m (fun j _ => intFinSum_nonneg m (fun k _ => int_sq_nonneg (t * a i j k + s * b i j k))))
    have he : intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => (t * a i j k + s * b i j k) * (t * a i j k + s * b i j k)) m) m) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => intFinSum (fun k => (t * a i j k + s * b i j k) * (t * a i j k + s * b i j k)) m) m =
          (t * t) * intFinSum (fun j => intFinSum (fun k => a i j k * a i j k) m) m +
          2 * (t * s) * intFinSum (fun j => intFinSum (fun k => a i j k * b i j k) m) m +
          (s * s) * intFinSum (fun j => intFinSum (fun k => b i j k * b i j k) m) m := by
        intro i _
        have hj : ∀ j, j < m → intFinSum (fun k => (t * a i j k + s * b i j k) * (t * a i j k + s * b i j k)) m =
            (t * t) * intFinSum (fun k => a i j k * a i j k) m +
            2 * (t * s) * intFinSum (fun k => a i j k * b i j k) m +
            (s * s) * intFinSum (fun k => b i j k * b i j k) m := by
          intro j _
          rw [intFinSum_congr m (fun k _ => by grind : ∀ k, k < m →
                (t * a i j k + s * b i j k) * (t * a i j k + s * b i j k) =
                (t * t) * (a i j k * a i j k) + 2 * (t * s) * (a i j k * b i j k) + (s * s) * (b i j k * b i j k)),
              intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
        rw [intFinSum_congr m hj, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def f7Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (7 - x % 7) % 7 + 7 * f7Neg n (x / 7)

def f7Scale (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)

theorem f7Add_lt : ∀ n x y, f7Add n x y < 7 ^ n
  | 0, _, _ => by simp [f7Add]
  | n + 1, x, y => by
    simp only [f7Add, Nat.pow_succ]
    have hlt := f7Add_lt n (x / 7) (y / 7)
    omega

theorem f7Neg_lt : ∀ n x, f7Neg n x < 7 ^ n
  | 0, _ => by simp [f7Neg]
  | n + 1, x => by
    simp only [f7Neg, Nat.pow_succ]
    have hlt := f7Neg_lt n (x / 7)
    omega

theorem f7Scale_lt (c : Nat) : ∀ n x, f7Scale c n x < 7 ^ n
  | 0, _ => by simp [f7Scale]
  | n + 1, x => by
    simp only [f7Scale, Nat.pow_succ]
    have hlt := f7Scale_lt c n (x / 7)
    omega

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add]
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem f7Add_zero_right : ∀ n x, x < 7 ^ n → f7Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f7Add, hx]
  | n + 1, x, hx => by
    simp only [f7Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [f7Add_zero_right n (x / 7) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f7Add_assoc : ∀ n x y z, f7Add n (f7Add n x y) z = f7Add n x (f7Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f7Add]
    have hm1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    have hm2 : ((y % 7 + z % 7) % 7 + 7 * f7Add n (y / 7) (z / 7)) % 7 = (y % 7 + z % 7) % 7 := by omega
    have hd2 : ((y % 7 + z % 7) % 7 + 7 * f7Add n (y / 7) (z / 7)) / 7 = f7Add n (y / 7) (z / 7) := by omega
    rw [hm1, hd1, hm2, hd2, f7Add_assoc n (x / 7) (y / 7) (z / 7)]
    omega

theorem f7Add_neg_self : ∀ n x, f7Add n x (f7Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Add, f7Neg]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Add_neg_self n (x / 7)]
    omega

theorem f7Scale_add (c : Nat) : ∀ n x y, f7Scale c n (f7Add n x y) = f7Add n (f7Scale c n x) (f7Scale c n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add, f7Scale]
    have hm1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    have hm2 : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) % 7 = (c * (x % 7)) % 7 := by omega
    have hd2 : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) / 7 = f7Scale c n (x / 7) := by omega
    have hm3 : ((c * (y % 7)) % 7 + 7 * f7Scale c n (y / 7)) % 7 = (c * (y % 7)) % 7 := by omega
    have hd3 : ((c * (y % 7)) % 7 + 7 * f7Scale c n (y / 7)) / 7 = f7Scale c n (y / 7) := by omega
    rw [hm1, hd1, hm2, hd2, hm3, hd3, f7Scale_add c n (x / 7) (y / 7)]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    grind

theorem f7Scale_6_eq_neg : ∀ n x, f7Scale 6 n x = f7Neg n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Scale, f7Neg, f7Scale_6_eq_neg n (x / 7)]
    congr 1
    omega

theorem f7Neg_add (n a b : Nat) : f7Neg n (f7Add n a b) = f7Add n (f7Neg n a) (f7Neg n b) := by
  rw [← f7Scale_6_eq_neg, ← f7Scale_6_eq_neg, ← f7Scale_6_eq_neg, f7Scale_add]

theorem f7Neg_neg (n x : Nat) (hx : x < 7 ^ n) : f7Neg n (f7Neg n x) = x := by
  have hneg := f7Add_neg_self n (f7Neg n x)
  have h1 : f7Add n x (f7Add n (f7Neg n x) (f7Neg n (f7Neg n x))) = x := by
    rw [hneg, f7Add_zero_right n x hx]
  rw [← f7Add_assoc, f7Add_neg_self, f7Add_comm, f7Add_zero_right n _ (f7Neg_lt n _)] at h1
  exact h1

theorem f7Scale_neg_comm (c : Nat) : ∀ n x, f7Scale c n (f7Neg n x) = f7Neg n (f7Scale c n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Scale, f7Neg]
    have hm1 : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd1 : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    have hm2 : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) % 7 = (c * (x % 7)) % 7 := by omega
    have hd2 : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) / 7 = f7Scale c n (x / 7) := by omega
    rw [hm1, hd1, hm2, hd2, f7Scale_neg_comm c n (x / 7)]
    congr 1
    rw [Nat.mul_mod c ((7 - x % 7) % 7), Nat.mod_mod, ← Nat.mul_mod]
    have hle : x % 7 <= 7 := by omega
    have hsum : c * (7 - x % 7) + c * (x % 7) = 7 * c := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle, Nat.mul_comm]
    have hmod0 : (c * (7 - x % 7) + c * (x % 7)) % 7 = 0 := by
      rw [hsum]
      omega
    rw [Nat.add_mod] at hmod0
    omega

theorem f7Scale_succ_eq_add (c : Nat) : ∀ n x, f7Scale (c + 1) n x = f7Add n x (f7Scale c n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Scale, f7Add]
    have hm : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) % 7 = (c * (x % 7)) % 7 := by omega
    have hd : ((c * (x % 7)) % 7 + 7 * f7Scale c n (x / 7)) / 7 = f7Scale c n (x / 7) := by omega
    rw [hm, hd, f7Scale_succ_eq_add c n (x / 7)]
    congr 1
    have hmod : ((c + 1) * (x % 7)) % 7 = (x % 7 + (c * (x % 7)) % 7) % 7 := by
      calc ((c + 1) * (x % 7)) % 7
          = (x % 7 + c * (x % 7)) % 7 := by congr 1; grind
        _ = ((x % 7) % 7 + (c * (x % 7)) % 7) % 7 := Nat.add_mod _ _ 7
        _ = (x % 7 + (c * (x % 7)) % 7) % 7 := by rw [Nat.mod_mod]
    exact hmod

theorem f7Scale_1 : ∀ n x, x < 7 ^ n → f7Scale 1 n x = x
  | 0, x, hx => by simp at hx; simp [f7Scale, hx]
  | n + 1, x, hx => by
    simp only [f7Scale, Nat.one_mul, Nat.mod_mod]
    rw [f7Scale_1 n (x / 7) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f7Scale_2_eq_add (n x : Nat) (hx : x < 7 ^ n) : f7Scale 2 n x = f7Add n x x := by
  rw [f7Scale_succ_eq_add 1, f7Scale_1 n x hx]

theorem f7Scale_add_coeff (a b : Nat) :
    ∀ n x, f7Scale (a + b) n x = f7Add n (f7Scale a n x) (f7Scale b n x)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Scale, f7Add]
    have hm1 : ((a * (x % 7)) % 7 + 7 * f7Scale a n (x / 7)) % 7 = (a * (x % 7)) % 7 := by omega
    have hd1 : ((a * (x % 7)) % 7 + 7 * f7Scale a n (x / 7)) / 7 = f7Scale a n (x / 7) := by omega
    have hm2 : ((b * (x % 7)) % 7 + 7 * f7Scale b n (x / 7)) % 7 = (b * (x % 7)) % 7 := by omega
    have hd2 : ((b * (x % 7)) % 7 + 7 * f7Scale b n (x / 7)) / 7 = f7Scale b n (x / 7) := by omega
    rw [hm1, hd1, hm2, hd2, f7Scale_add_coeff a b n (x / 7)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    grind

theorem intFinSum_f7Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f7Add n x t)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f, t => by simp [intFinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, intFinSum_base7_split, intFinSum_base7_split]
    have hin : ∀ r, r < 7 →
        intFinSum (fun q => f (f7Add (n + 1) (r + 7 * q) t)) (7 ^ n) =
        intFinSum (fun q => f ((r + t % 7) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 7 ^ n →
          f (f7Add (n + 1) (r + 7 * q) t) = f ((r + t % 7) % 7 + 7 * f7Add n q (t / 7)) := by
        intro q _
        simp only [f7Add]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (7 ^ n) hc]
      exact intFinSum_f7Add_eq n (fun q => f ((r + t % 7) % 7 + 7 * q)) (t / 7)
    rw [intFinSum_congr 7 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    change intFinSum (fun r => S ((r + t % 7) % 7)) 7 = intFinSum S 7
    match ht with
    | Or.inl h0 => simp [h0, intFinSum]
    | Or.inr (Or.inl h1) => simp [h1, intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h2)) => simp [h2, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => simp [h3, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) => simp [h4, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) => simp [h5, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) => simp [h6, intFinSum]; omega

theorem intFinSum_f7Scale_bijective (c : Nat)
    (hc : c % 7 = 1 ∨ c % 7 = 2 ∨ c % 7 = 3 ∨ c % 7 = 4 ∨ c % 7 = 5 ∨ c % 7 = 6) :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f7Scale c n x)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f => by simp [intFinSum, f7Scale]
  | n + 1, f => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, intFinSum_base7_split, intFinSum_base7_split]
    have hin : ∀ r, r < 7 →
        intFinSum (fun q => f (f7Scale c (n + 1) (r + 7 * q))) (7 ^ n) =
        intFinSum (fun q => f ((c * r) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hcon : ∀ q, q < 7 ^ n →
          f (f7Scale c (n + 1) (r + 7 * q)) = f ((c * r) % 7 + 7 * f7Scale c n q) := by
        intro q _
        simp only [f7Scale]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (7 ^ n) hcon]
      exact intFinSum_f7Scale_bijective c hc n (fun q => f ((c * r) % 7 + 7 * q))
    rw [intFinSum_congr 7 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have hcm : ∀ r, (c * r) % 7 = ((c % 7) * r) % 7 := fun r => by
      rw [Nat.mul_mod c r, Nat.mul_mod (c % 7) r, Nat.mod_mod]
    change intFinSum (fun r => S ((c * r) % 7)) 7 = intFinSum S 7
    rw [intFinSum_congr 7 (fun r _ => by rw [hcm r])]
    match hc with
    | Or.inl h1 => rw [h1]; simp [intFinSum]
    | Or.inr (Or.inl h2) => rw [h2]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h3)) => rw [h3]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h4))) => rw [h4]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))) => rw [h5]; simp [intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))) => rw [h6]; simp [intFinSum]; omega

/-! ### Part 2: Exact 3-Term Balanced 5-AP Identity & Sharp Constant-1 `U^4` GvN on `F_7^n` -/

def T5_f7 (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f7Add n x d) * f2 (f7Add n x (f7Scale 2 n d)) *
    f3 (f7Add n x (f7Scale 3 n d)) * f4 (f7Add n x (f7Scale 4 n d))) (7 ^ n)) (7 ^ n)

def T5_set7 (n : Nat) (A : Nat → Bool) : Int :=
  T5_f7 n (fun x => indInt (A x)) (fun x => indInt (A x)) (fun x => indInt (A x))
    (fun x => indInt (A x)) (fun x => indInt (A x))

def card7 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (7 ^ n)

def d1_7 (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f7Add n x h)

def d2_7 (n : Nat) (f : Nat → Int) (h1 h2 x : Nat) : Int := d1_7 n (d1_7 n f h1) h2 x

def d3_7 (n : Nat) (f : Nat → Int) (h1 h2 h3 x : Nat) : Int := d1_7 n (d2_7 n f h1 h2) h3 x

def U4_f7 (n : Nat) (f : Nat → Int) : Int :=
  let M := 7 ^ n
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
    let s := intFinSum (fun x => d3_7 n f h1 h2 h3 x) M; s * s) M) M) M

/-- **EXACT 3-TERM BALANCED 5-AP TELESCOPING IDENTITY ON `F_7^n`** (terms 4 & 5 vanish identically!): -/
theorem f7_5ap_balanced_3term_identity (n : Nat) (A : Nat → Bool) :
    let M := (7 ^ n : Int)
    let a := card7 n A
    let g : Nat → Int := fun x => indInt (A x)
    let f : Nat → Int := fun x => M * g x - a
    (M * M * M) * T5_set7 n A - a ^ 5 =
      (M * M) * T5_f7 n f g g g g + (a * M) * T5_f7 n f g g g (fun _ => 1) +
      (a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1) := by
  dsimp only
  let M7 := 7 ^ n
  let M := (7 ^ n : Int)
  let a := card7 n A
  let g : Nat → Int := fun x => indInt (A x)
  let f : Nat → Int := fun x => M * g x - a
  have hM7_cast : (M7 : Int) = M := by
    dsimp only [M7, M]
    rw [Int.natCast_pow]
    rfl
  have hf0 : intFinSum f M7 = 0 := by
    dsimp only [f]
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const, hM7_cast]
    dsimp only [a, card7, g, M7]
    grind
  have htel : (M * M) * ((M * M * M) * T5_set7 n A - a ^ 5) =
      (M ^ 4) * T5_f7 n f g g g g + (a * M ^ 3) * T5_f7 n (fun _ => 1) f g g g +
      (a * a * (M * M)) * T5_f7 n (fun _ => 1) (fun _ => 1) f g g +
      (a * a * a * M) * T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) f g +
      (a ^ 4) * T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) f := by
    unfold T5_set7 T5_f7
    have hconst : (M * M) * a ^ 5 = intFinSum (fun _ => intFinSum (fun _ => a ^ 5) M7) M7 := by
      simp only [intFinSum_const, hM7_cast]
      grind
    have hL : (M * M) * ((M * M * M) * intFinSum (fun x => intFinSum (fun d =>
                g x * g (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7) M7) =
              intFinSum (fun x => intFinSum (fun d =>
                (M * g x) * (M * g (f7Add n x d)) * (M * g (f7Add n x (f7Scale 2 n d))) *
                (M * g (f7Add n x (f7Scale 3 n d))) * (M * g (f7Add n x (f7Scale 4 n d)))) M7) M7 := by
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr M7
      intro x _
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_congr M7
      intro d _
      grind
    rw [Int.mul_sub, hL, hconst, ← intFinSum_sub]
    have hsub_in : ∀ x, x < M7 →
        intFinSum (fun d =>
          (M * g x) * (M * g (f7Add n x d)) * (M * g (f7Add n x (f7Scale 2 n d))) *
          (M * g (f7Add n x (f7Scale 3 n d))) * (M * g (f7Add n x (f7Scale 4 n d)))) M7 -
        intFinSum (fun _ => a ^ 5) M7 =
        intFinSum (fun d =>
          (M ^ 4) * (f x * g (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                     g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * M ^ 3) * (1 * f (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                         g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * a * (M * M)) * (1 * 1 * f (f7Add n x (f7Scale 2 n d)) *
                               g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * a * a * M) * (1 * 1 * 1 * f (f7Add n x (f7Scale 3 n d)) *
                             g (f7Add n x (f7Scale 4 n d))) +
          (a ^ 4) * (1 * 1 * 1 * 1 * f (f7Add n x (f7Scale 4 n d)))) M7 := by
      intro x _
      rw [← intFinSum_sub]
      apply intFinSum_congr M7
      intro d _
      dsimp only [f]
      grind
    rw [intFinSum_congr M7 hsub_in]
    have hsp : ∀ x, x < M7 →
        intFinSum (fun d =>
          (M ^ 4) * (f x * g (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                     g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * M ^ 3) * (1 * f (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                         g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * a * (M * M)) * (1 * 1 * f (f7Add n x (f7Scale 2 n d)) *
                               g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) +
          (a * a * a * M) * (1 * 1 * 1 * f (f7Add n x (f7Scale 3 n d)) *
                             g (f7Add n x (f7Scale 4 n d))) +
          (a ^ 4) * (1 * 1 * 1 * 1 * f (f7Add n x (f7Scale 4 n d)))) M7 =
        (M ^ 4) * intFinSum (fun d => f x * g (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                                      g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 +
        (a * M ^ 3) * intFinSum (fun d => 1 * f (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                                          g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 +
        (a * a * (M * M)) * intFinSum (fun d => 1 * 1 * f (f7Add n x (f7Scale 2 n d)) *
                                                g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 +
        (a * a * a * M) * intFinSum (fun d => 1 * 1 * 1 * f (f7Add n x (f7Scale 3 n d)) *
                                              g (f7Add n x (f7Scale 4 n d))) M7 +
        (a ^ 4) * intFinSum (fun d => 1 * 1 * 1 * 1 * f (f7Add n x (f7Scale 4 n d))) M7 := by
      intro x _
      rw [intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_add,
          intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left,
          intFinSum_mul_left, intFinSum_mul_left]
    rw [intFinSum_congr M7 hsp, intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left,
        intFinSum_mul_left, intFinSum_mul_left]
  -- Terms 4 & 5 vanish identically, Terms 2 & 3 shift cleanly!
  have ht5_0 : T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) f = 0 := by
    unfold T5_f7
    rw [intFinSum_swap]
    rw [intFinSum_congr M7 (fun d _ => by
      simp only [Int.one_mul]
      rw [intFinSum_f7Add_eq n f (f7Scale 4 n d), hf0]), intFinSum_zero]
  have ht4_0 : T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) f g = 0 := by
    unfold T5_f7
    rw [intFinSum_swap]
    have hd : ∀ d, d < M7 →
        intFinSum (fun x => 1 * 1 * 1 * f (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 =
        intFinSum (fun u => f u * g (f7Add n u d)) M7 := by
      intro d _
      simp only [Int.one_mul]
      rw [← intFinSum_f7Add_eq n (fun u => f u * g (f7Add n u d)) (f7Scale 3 n d)]
      apply intFinSum_congr M7
      intro x _
      have he : f7Add n (f7Add n x (f7Scale 3 n d)) d = f7Add n x (f7Scale 4 n d) := by
        rw [f7Add_assoc, f7Add_comm n (f7Scale 3 n d), ← f7Scale_succ_eq_add 3]
      rw [he]
    rw [intFinSum_congr M7 hd, intFinSum_swap]
    have hu : ∀ u, u < M7 → intFinSum (fun d => f u * g (f7Add n u d)) M7 = f u * intFinSum g M7 := by
      intro u _
      rw [intFinSum_mul_left]
      congr 1
      rw [intFinSum_congr M7 (fun d _ => by rw [f7Add_comm]), intFinSum_f7Add_eq n g u]
    rw [intFinSum_congr M7 hu, intFinSum_mul_right, hf0, Int.zero_mul]
  have ht3_sh : T5_f7 n (fun _ => 1) (fun _ => 1) f g g = T5_f7 n f g g (fun _ => 1) (fun _ => 1) := by
    unfold T5_f7
    rw [intFinSum_swap]
    have hd : ∀ d, d < M7 →
        intFinSum (fun x => 1 * 1 * f (f7Add n x (f7Scale 2 n d)) *
                            g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 =
        intFinSum (fun u => f u * g (f7Add n u d) * g (f7Add n u (f7Scale 2 n d)) * 1 * 1) M7 := by
      intro d _
      rw [← intFinSum_f7Add_eq n
            (fun u => f u * g (f7Add n u d) * g (f7Add n u (f7Scale 2 n d)) * 1 * 1)
            (f7Scale 2 n d)]
      apply intFinSum_congr M7
      intro x _
      have e3 : f7Add n (f7Add n x (f7Scale 2 n d)) d = f7Add n x (f7Scale 3 n d) := by
        rw [f7Add_assoc, f7Add_comm n (f7Scale 2 n d), ← f7Scale_succ_eq_add 2]
      have e4 : f7Add n (f7Add n x (f7Scale 2 n d)) (f7Scale 2 n d) = f7Add n x (f7Scale 4 n d) := by
        rw [f7Add_assoc, ← f7Scale_add_coeff 2 2]
      rw [e3, e4]
      grind
    rw [intFinSum_congr M7 hd, intFinSum_swap]
  have ht2_sh : T5_f7 n (fun _ => 1) f g g g = T5_f7 n f g g g (fun _ => 1) := by
    unfold T5_f7
    rw [intFinSum_swap]
    have hd : ∀ d, d < M7 →
        intFinSum (fun x => 1 * f (f7Add n x d) * g (f7Add n x (f7Scale 2 n d)) *
                            g (f7Add n x (f7Scale 3 n d)) * g (f7Add n x (f7Scale 4 n d))) M7 =
        intFinSum (fun u => f u * g (f7Add n u d) * g (f7Add n u (f7Scale 2 n d)) *
                            g (f7Add n u (f7Scale 3 n d)) * 1) M7 := by
      intro d hd_lt
      rw [← intFinSum_f7Add_eq n
            (fun u => f u * g (f7Add n u d) * g (f7Add n u (f7Scale 2 n d)) *
                      g (f7Add n u (f7Scale 3 n d)) * 1) d]
      apply intFinSum_congr M7
      intro x _
      have e2 : f7Add n (f7Add n x d) d = f7Add n x (f7Scale 2 n d) := by
        rw [f7Add_assoc, ← f7Scale_2_eq_add n d hd_lt]
      have e3 : f7Add n (f7Add n x d) (f7Scale 2 n d) = f7Add n x (f7Scale 3 n d) := by
        rw [f7Add_assoc, ← f7Scale_succ_eq_add 2]
      have e4 : f7Add n (f7Add n x d) (f7Scale 3 n d) = f7Add n x (f7Scale 4 n d) := by
        rw [f7Add_assoc, ← f7Scale_succ_eq_add 3]
      rw [e2, e3, e4]
      grind
    rw [intFinSum_congr M7 hd, intFinSum_swap]
  rw [ht5_0, ht4_0, ht3_sh, ht2_sh] at htel
  have hM2_pos : (0 : Int) < M * M := by
    have hpNat : 0 < M7 := Nat.pow_pos (by omega)
    have hp : (0 : Int) < M := by
      rw [← hM7_cast]
      exact Int.natCast_pos.mpr hpNat
    exact Int.mul_pos hp hp
  have hdiff : (M * M) * (((M * M * M) * T5_set7 n A - a ^ 5) -
      ((M * M) * T5_f7 n f g g g g + (a * M) * T5_f7 n f g g g (fun _ => 1) +
       (a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1))) = 0 := by grind
  by_cases heq : (M * M * M) * T5_set7 n A - a ^ 5 =
      (M * M) * T5_f7 n f g g g g + (a * M) * T5_f7 n f g g g (fun _ => 1) +
      (a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1)
  · exact heq
  · exfalso
    have hne : ((M * M * M) * T5_set7 n A - a ^ 5) -
        ((M * M) * T5_f7 n f g g g g + (a * M) * T5_f7 n f g g g (fun _ => 1) +
         (a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1)) ≠ 0 := by omega
    match Int.lt_or_gt_of_ne hne with
    | Or.inl hn =>
      have hneg := Int.mul_neg_of_pos_of_neg hM2_pos hn
      omega
    | Or.inr hp =>
      have hpos := Int.mul_pos hM2_pos hp
      omega

/-- Helper: 1-step bounded elimination of the last factor in a 5-AP sum on `F_7^n`. -/
theorem f7_step_elim_4 (n : Nat) (g0 g1 g2 g3 g4 : Nat → Int)
    (h4 : ∀ x, x < 7 ^ n → g4 x * g4 x <= 1) :
    let M : Nat := 7 ^ n
    (T5_f7 n g0 g1 g2 g3 g4) * (T5_f7 n g0 g1 g2 g3 g4) <=
      (M : Int) * intFinSum (fun h1 => intFinSum (fun x => intFinSum (fun d =>
        d1_7 n g0 (f7Scale 4 n h1) x *
        d1_7 n g1 (f7Scale 3 n h1) (f7Add n x d) *
        d1_7 n g2 (f7Scale 2 n h1) (f7Add n x (f7Scale 2 n d)) *
        d1_7 n g3 h1 (f7Add n x (f7Scale 3 n d))) M) M) M := by
  dsimp only
  let M := 7 ^ n
  let A : Nat → Int := fun y => intFinSum (fun d =>
    g0 (f7Add n y (f7Neg n (f7Scale 4 n d))) * g1 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
    g2 (f7Add n y (f7Neg n (f7Scale 2 n d))) * g3 (f7Add n y (f7Neg n d))) M
  have hT : T5_f7 n g0 g1 g2 g3 g4 = intFinSum (fun y => g4 y * A y) M := by
    unfold T5_f7
    dsimp only [A]
    rw [intFinSum_swap]
    have hd : ∀ d, d < M →
        intFinSum (fun x => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d)) *
                            g3 (f7Add n x (f7Scale 3 n d)) * g4 (f7Add n x (f7Scale 4 n d))) M =
        intFinSum (fun y => g4 y * (g0 (f7Add n y (f7Neg n (f7Scale 4 n d))) *
                                    g1 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
                                    g2 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                                    g3 (f7Add n y (f7Neg n d)))) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n
            (fun y => g4 y * (g0 (f7Add n y (f7Neg n (f7Scale 4 n d))) *
                              g1 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
                              g2 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                              g3 (f7Add n y (f7Neg n d)))) (f7Scale 4 n d)]
      apply intFinSum_congr M
      intro x hx
      have c0 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 4 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 3 n d)) = f7Add n x d := by
        rw [f7Scale_succ_eq_add 3, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      have c2 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 2 n d)) = f7Add n x (f7Scale 2 n d) := by
        rw [f7Scale_add_coeff 2 2, f7Add_assoc, f7Add_assoc, f7Add_neg_self,
            f7Add_zero_right n _ (f7Scale_lt 2 n d)]
      have c3 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n d) = f7Add n x (f7Scale 3 n d) := by
        rw [f7Scale_succ_eq_add 3, f7Add_comm n d (f7Scale 3 n d), f7Add_assoc, f7Add_assoc,
            f7Add_neg_self, f7Add_zero_right n _ (f7Scale_lt 3 n d)]
      rw [c0, c1, c2, c3]
      grind
    rw [intFinSum_congr M hd, intFinSum_swap]
    apply intFinSum_congr M
    intro y _
    rw [intFinSum_mul_left]
  rw [hT]
  have hcs := int_cs_1d g4 A M
  have hL4 : intFinSum (fun y => g4 y * g4 y) M <= (M : Int) := by
    have hs := intFinSum_mono M h4
    rw [intFinSum_const, Int.mul_one] at hs
    exact hs
  have hA : intFinSum (fun y => A y * A y) M =
      intFinSum (fun h1 => intFinSum (fun x => intFinSum (fun d =>
        d1_7 n g0 (f7Scale 4 n h1) x * d1_7 n g1 (f7Scale 3 n h1) (f7Add n x d) *
        d1_7 n g2 (f7Scale 2 n h1) (f7Add n x (f7Scale 2 n d)) *
        d1_7 n g3 h1 (f7Add n x (f7Scale 3 n d))) M) M) M := by
    have hexp : ∀ y, y < M →
        A y * A y = intFinSum (fun d => intFinSum (fun h1 =>
          d1_7 n g0 (f7Scale 4 n h1) (f7Add n y (f7Neg n (f7Scale 4 n d))) *
          d1_7 n g1 (f7Scale 3 n h1) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
          d1_7 n g2 (f7Scale 2 n h1) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g3 h1 (f7Add n y (f7Neg n d))) M) M := by
      intro y _
      dsimp only [A]
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro d _
      rw [← intFinSum_mul_left]
      rw [← intFinSum_f7Add_eq n (fun d2 =>
        (g0 (f7Add n y (f7Neg n (f7Scale 4 n d))) * g1 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
         g2 (f7Add n y (f7Neg n (f7Scale 2 n d))) * g3 (f7Add n y (f7Neg n d))) *
        (g0 (f7Add n y (f7Neg n (f7Scale 4 n d2))) * g1 (f7Add n y (f7Neg n (f7Scale 3 n d2))) *
         g2 (f7Add n y (f7Neg n (f7Scale 2 n d2))) * g3 (f7Add n y (f7Neg n d2)))) d]
      rw [← intFinSum_f7Scale_bijective 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) n]
      apply intFinSum_congr M
      intro h1 hh1
      unfold d1_7
      have hsc_neg : ∀ c, f7Add n y (f7Neg n (f7Scale c n (f7Add n (f7Scale 6 n h1) d))) =
                          f7Add n (f7Add n y (f7Neg n (f7Scale c n d))) (f7Scale c n h1) := fun c => by
        rw [f7Scale_add, f7Neg_add, f7Scale_6_eq_neg, f7Scale_neg_comm,
            f7Neg_neg n _ (f7Scale_lt c n h1), f7Add_comm n (f7Scale c n h1), ← f7Add_assoc]
      have e1 : f7Add n y (f7Neg n (f7Add n (f7Scale 6 n h1) d)) =
                f7Add n (f7Add n y (f7Neg n d)) h1 := by
        rw [f7Neg_add, f7Scale_6_eq_neg, f7Neg_neg n h1 hh1, f7Add_comm n h1, ← f7Add_assoc]
      rw [hsc_neg 4, hsc_neg 3, hsc_neg 2, e1]
      grind
    rw [intFinSum_congr M hexp, intFinSum_swap]
    have hsh : ∀ d, d < M →
        intFinSum (fun y => intFinSum (fun h1 =>
          d1_7 n g0 (f7Scale 4 n h1) (f7Add n y (f7Neg n (f7Scale 4 n d))) *
          d1_7 n g1 (f7Scale 3 n h1) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
          d1_7 n g2 (f7Scale 2 n h1) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g3 h1 (f7Add n y (f7Neg n d))) M) M =
        intFinSum (fun x => intFinSum (fun h1 =>
          d1_7 n g0 (f7Scale 4 n h1) x * d1_7 n g1 (f7Scale 3 n h1) (f7Add n x d) *
          d1_7 n g2 (f7Scale 2 n h1) (f7Add n x (f7Scale 2 n d)) *
          d1_7 n g3 h1 (f7Add n x (f7Scale 3 n d))) M) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n (fun y => intFinSum (fun h1 =>
        d1_7 n g0 (f7Scale 4 n h1) (f7Add n y (f7Neg n (f7Scale 4 n d))) *
        d1_7 n g1 (f7Scale 3 n h1) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
        d1_7 n g2 (f7Scale 2 n h1) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
        d1_7 n g3 h1 (f7Add n y (f7Neg n d))) M) (f7Scale 4 n d)]
      apply intFinSum_congr M
      intro x hx
      apply intFinSum_congr M
      intro h1 _
      have c0 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 4 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 3 n d)) = f7Add n x d := by
        rw [f7Scale_succ_eq_add 3, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      have c2 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n (f7Scale 2 n d)) = f7Add n x (f7Scale 2 n d) := by
        rw [f7Scale_add_coeff 2 2, f7Add_assoc, f7Add_assoc, f7Add_neg_self,
            f7Add_zero_right n _ (f7Scale_lt 2 n d)]
      have c3 : f7Add n (f7Add n x (f7Scale 4 n d)) (f7Neg n d) = f7Add n x (f7Scale 3 n d) := by
        rw [f7Scale_succ_eq_add 3, f7Add_comm n d (f7Scale 3 n d), f7Add_assoc, f7Add_assoc,
            f7Add_neg_self, f7Add_zero_right n _ (f7Scale_lt 3 n d)]
      rw [c0, c1, c2, c3]
    rw [intFinSum_congr M hsh, intFinSum_swap]
    rw [intFinSum_congr M (fun x _ => intFinSum_swap _ M M), intFinSum_swap]
  have hAnn : 0 <= intFinSum (fun y => A y * A y) M := intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)
  have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL4 hAnn)
  rw [hA] at hres
  exact hres

theorem f7_step_elim_3 (n : Nat) (g0 g1 g2 g3 : Nat → Int)
    (h3 : ∀ x, x < 7 ^ n → g3 x * g3 x <= 1) :
    let M := 7 ^ n
    (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d)) *
                                              g3 (f7Add n x (f7Scale 3 n d))) M) M) *
    (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d)) *
                                              g3 (f7Add n x (f7Scale 3 n d))) M) M) <=
      (M : Int) * intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
        d1_7 n g0 (f7Scale 3 n h2) x * d1_7 n g1 (f7Scale 2 n h2) (f7Add n x d) *
        d1_7 n g2 h2 (f7Add n x (f7Scale 2 n d))) M) M) M := by
  dsimp only
  let M := 7 ^ n
  let A : Nat → Int := fun y => intFinSum (fun d =>
    g0 (f7Add n y (f7Neg n (f7Scale 3 n d))) * g1 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
    g2 (f7Add n y (f7Neg n d))) M
  have hT : intFinSum (fun x => intFinSum (fun d =>
              g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d)) *
              g3 (f7Add n x (f7Scale 3 n d))) M) M =
            intFinSum (fun y => g3 y * A y) M := by
    rw [intFinSum_swap]
    have hd : ∀ d, d < M →
        intFinSum (fun x => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d)) *
                            g3 (f7Add n x (f7Scale 3 n d))) M =
        intFinSum (fun y => g3 y * (g0 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
                                    g1 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                                    g2 (f7Add n y (f7Neg n d)))) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n
            (fun y => g3 y * (g0 (f7Add n y (f7Neg n (f7Scale 3 n d))) *
                              g1 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                              g2 (f7Add n y (f7Neg n d)))) (f7Scale 3 n d)]
      apply intFinSum_congr M
      intro x hx
      have c0 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n (f7Scale 3 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n (f7Scale 2 n d)) = f7Add n x d := by
        rw [f7Scale_succ_eq_add 2, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      have c2 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n d) = f7Add n x (f7Scale 2 n d) := by
        rw [f7Scale_succ_eq_add 2, f7Add_comm n d (f7Scale 2 n d), f7Add_assoc, f7Add_assoc,
            f7Add_neg_self, f7Add_zero_right n _ (f7Scale_lt 2 n d)]
      rw [c0, c1, c2]
      grind
    rw [intFinSum_congr M hd, intFinSum_swap]
    apply intFinSum_congr M
    intro y _
    dsimp only [A]
    rw [intFinSum_mul_left]
  rw [hT]
  have hcs := int_cs_1d g3 A M
  have hL3 : intFinSum (fun y => g3 y * g3 y) M <= (M : Int) := by
    have hs := intFinSum_mono M h3
    rw [intFinSum_const, Int.mul_one] at hs
    exact hs
  have hA : intFinSum (fun y => A y * A y) M =
      intFinSum (fun h2 => intFinSum (fun x => intFinSum (fun d =>
        d1_7 n g0 (f7Scale 3 n h2) x * d1_7 n g1 (f7Scale 2 n h2) (f7Add n x d) *
        d1_7 n g2 h2 (f7Add n x (f7Scale 2 n d))) M) M) M := by
    have hexp : ∀ y, y < M →
        A y * A y = intFinSum (fun d => intFinSum (fun h2 =>
          d1_7 n g0 (f7Scale 3 n h2) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
          d1_7 n g1 (f7Scale 2 n h2) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g2 h2 (f7Add n y (f7Neg n d))) M) M := by
      intro y _
      dsimp only [A]
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro d _
      rw [← intFinSum_mul_left]
      rw [← intFinSum_f7Add_eq n (fun d2 =>
        (g0 (f7Add n y (f7Neg n (f7Scale 3 n d))) * g1 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
         g2 (f7Add n y (f7Neg n d))) *
        (g0 (f7Add n y (f7Neg n (f7Scale 3 n d2))) * g1 (f7Add n y (f7Neg n (f7Scale 2 n d2))) *
         g2 (f7Add n y (f7Neg n d2)))) d]
      rw [← intFinSum_f7Scale_bijective 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) n]
      apply intFinSum_congr M
      intro h2 hh2
      unfold d1_7
      have hsc_neg : ∀ c, f7Add n y (f7Neg n (f7Scale c n (f7Add n (f7Scale 6 n h2) d))) =
                          f7Add n (f7Add n y (f7Neg n (f7Scale c n d))) (f7Scale c n h2) := fun c => by
        rw [f7Scale_add, f7Neg_add, f7Scale_6_eq_neg, f7Scale_neg_comm,
            f7Neg_neg n _ (f7Scale_lt c n h2), f7Add_comm n (f7Scale c n h2), ← f7Add_assoc]
      have e1 : f7Add n y (f7Neg n (f7Add n (f7Scale 6 n h2) d)) =
                f7Add n (f7Add n y (f7Neg n d)) h2 := by
        rw [f7Neg_add, f7Scale_6_eq_neg, f7Neg_neg n h2 hh2, f7Add_comm n h2, ← f7Add_assoc]
      rw [hsc_neg 3, hsc_neg 2, e1]
      grind
    rw [intFinSum_congr M hexp, intFinSum_swap]
    have hsh : ∀ d, d < M →
        intFinSum (fun y => intFinSum (fun h2 =>
          d1_7 n g0 (f7Scale 3 n h2) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
          d1_7 n g1 (f7Scale 2 n h2) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g2 h2 (f7Add n y (f7Neg n d))) M) M =
        intFinSum (fun x => intFinSum (fun h2 =>
          d1_7 n g0 (f7Scale 3 n h2) x * d1_7 n g1 (f7Scale 2 n h2) (f7Add n x d) *
          d1_7 n g2 h2 (f7Add n x (f7Scale 2 n d))) M) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n (fun y => intFinSum (fun h2 =>
        d1_7 n g0 (f7Scale 3 n h2) (f7Add n y (f7Neg n (f7Scale 3 n d))) *
        d1_7 n g1 (f7Scale 2 n h2) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
        d1_7 n g2 h2 (f7Add n y (f7Neg n d))) M) (f7Scale 3 n d)]
      apply intFinSum_congr M
      intro x hx
      apply intFinSum_congr M
      intro h2 _
      have c0 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n (f7Scale 3 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n (f7Scale 2 n d)) = f7Add n x d := by
        rw [f7Scale_succ_eq_add 2, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      have c2 : f7Add n (f7Add n x (f7Scale 3 n d)) (f7Neg n d) = f7Add n x (f7Scale 2 n d) := by
        rw [f7Scale_succ_eq_add 2, f7Add_comm n d (f7Scale 2 n d), f7Add_assoc, f7Add_assoc,
            f7Add_neg_self, f7Add_zero_right n _ (f7Scale_lt 2 n d)]
      rw [c0, c1, c2]
    rw [intFinSum_congr M hsh, intFinSum_swap]
    rw [intFinSum_congr M (fun x _ => intFinSum_swap _ M M), intFinSum_swap]
  have hAnn : 0 <= intFinSum (fun y => A y * A y) M := intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)
  have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL3 hAnn)
  rw [hA] at hres
  exact hres

theorem f7_step_elim_2 (n : Nat) (g0 g1 g2 : Nat → Int)
    (h2 : ∀ x, x < 7 ^ n → g2 x * g2 x <= 1) :
    let M := 7 ^ n
    (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d))) M) M) *
    (intFinSum (fun x => intFinSum (fun d => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d))) M) M) <=
      (M : Int) * intFinSum (fun h3 =>
        intFinSum (fun x => d1_7 n g0 (f7Scale 2 n h3) x) M *
        intFinSum (fun u => d1_7 n g1 h3 u) M) M := by
  dsimp only
  let M := 7 ^ n
  let A : Nat → Int := fun y => intFinSum (fun d =>
    g0 (f7Add n y (f7Neg n (f7Scale 2 n d))) * g1 (f7Add n y (f7Neg n d))) M
  have hT : intFinSum (fun x => intFinSum (fun d =>
              g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d))) M) M =
            intFinSum (fun y => g2 y * A y) M := by
    rw [intFinSum_swap]
    have hd : ∀ d, d < M →
        intFinSum (fun x => g0 x * g1 (f7Add n x d) * g2 (f7Add n x (f7Scale 2 n d))) M =
        intFinSum (fun y => g2 y * (g0 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                                    g1 (f7Add n y (f7Neg n d)))) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n
            (fun y => g2 y * (g0 (f7Add n y (f7Neg n (f7Scale 2 n d))) *
                              g1 (f7Add n y (f7Neg n d)))) (f7Scale 2 n d)]
      apply intFinSum_congr M
      intro x hx
      have c0 : f7Add n (f7Add n x (f7Scale 2 n d)) (f7Neg n (f7Scale 2 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 2 n d)) (f7Neg n d) = f7Add n x d := by
        rw [f7Scale_2_eq_add n d hd, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      rw [c0, c1]
      grind
    rw [intFinSum_congr M hd, intFinSum_swap]
    apply intFinSum_congr M
    intro y _
    dsimp only [A]
    rw [intFinSum_mul_left]
  rw [hT]
  have hcs := int_cs_1d g2 A M
  have hL2 : intFinSum (fun y => g2 y * g2 y) M <= (M : Int) := by
    have hs := intFinSum_mono M h2
    rw [intFinSum_const, Int.mul_one] at hs
    exact hs
  have hA : intFinSum (fun y => A y * A y) M =
      intFinSum (fun h3 => intFinSum (fun x => d1_7 n g0 (f7Scale 2 n h3) x) M *
                           intFinSum (fun u => d1_7 n g1 h3 u) M) M := by
    have hexp : ∀ y, y < M →
        A y * A y = intFinSum (fun d => intFinSum (fun h3 =>
          d1_7 n g0 (f7Scale 2 n h3) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g1 h3 (f7Add n y (f7Neg n d))) M) M := by
      intro y _
      dsimp only [A]
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro d _
      rw [← intFinSum_mul_left]
      rw [← intFinSum_f7Add_eq n (fun d2 =>
        (g0 (f7Add n y (f7Neg n (f7Scale 2 n d))) * g1 (f7Add n y (f7Neg n d))) *
        (g0 (f7Add n y (f7Neg n (f7Scale 2 n d2))) * g1 (f7Add n y (f7Neg n d2)))) d]
      rw [← intFinSum_f7Scale_bijective 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) n]
      apply intFinSum_congr M
      intro h3 hh3
      unfold d1_7
      have e2 : f7Add n y (f7Neg n (f7Scale 2 n (f7Add n (f7Scale 6 n h3) d))) =
                f7Add n (f7Add n y (f7Neg n (f7Scale 2 n d))) (f7Scale 2 n h3) := by
        rw [f7Scale_add, f7Neg_add, f7Scale_6_eq_neg, f7Scale_neg_comm,
            f7Neg_neg n _ (f7Scale_lt 2 n h3), f7Add_comm n (f7Scale 2 n h3), ← f7Add_assoc]
      have e1 : f7Add n y (f7Neg n (f7Add n (f7Scale 6 n h3) d)) =
                f7Add n (f7Add n y (f7Neg n d)) h3 := by
        rw [f7Neg_add, f7Scale_6_eq_neg, f7Neg_neg n h3 hh3, f7Add_comm n h3, ← f7Add_assoc]
      rw [e2, e1]
      grind
    rw [intFinSum_congr M hexp, intFinSum_swap]
    have hsh : ∀ d, d < M →
        intFinSum (fun y => intFinSum (fun h3 =>
          d1_7 n g0 (f7Scale 2 n h3) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
          d1_7 n g1 h3 (f7Add n y (f7Neg n d))) M) M =
        intFinSum (fun x => intFinSum (fun h3 =>
          d1_7 n g0 (f7Scale 2 n h3) x * d1_7 n g1 h3 (f7Add n x d)) M) M := by
      intro d hd
      rw [← intFinSum_f7Add_eq n (fun y => intFinSum (fun h3 =>
        d1_7 n g0 (f7Scale 2 n h3) (f7Add n y (f7Neg n (f7Scale 2 n d))) *
        d1_7 n g1 h3 (f7Add n y (f7Neg n d))) M) (f7Scale 2 n d)]
      apply intFinSum_congr M
      intro x hx
      apply intFinSum_congr M
      intro h3 _
      have c0 : f7Add n (f7Add n x (f7Scale 2 n d)) (f7Neg n (f7Scale 2 n d)) = x := by
        rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]
      have c1 : f7Add n (f7Add n x (f7Scale 2 n d)) (f7Neg n d) = f7Add n x d := by
        rw [f7Scale_2_eq_add n d hd, f7Add_assoc, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n d hd]
      rw [c0, c1]
    rw [intFinSum_congr M hsh, intFinSum_swap,
        intFinSum_congr M (fun x _ => intFinSum_swap _ M M), intFinSum_swap]
    apply intFinSum_congr M
    intro h3 _
    rw [← intFinSum_mul_right]
    apply intFinSum_congr M
    intro x _
    rw [intFinSum_mul_left]
    congr 1
    rw [intFinSum_congr M (fun d _ => by rw [f7Add_comm n x d]),
        intFinSum_f7Add_eq n (fun u => d1_7 n g1 h3 u) x]
  have hAnn : 0 <= intFinSum (fun y => A y * A y) M := intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)
  have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL2 hAnn)
  rw [hA] at hres
  exact hres

theorem d1_sq_le_1 (n : Nat) (g : Nat → Int) (h : Nat) (hg : ∀ x, x < 7 ^ n → g x * g x <= 1) :
    ∀ x, x < 7 ^ n → d1_7 n g h x * d1_7 n g h x <= 1 := by
  intro x hx
  unfold d1_7
  have hre : (g x * g (f7Add n x h)) * (g x * g (f7Add n x h)) =
             (g x * g x) * (g (f7Add n x h) * g (f7Add n x h)) := by grind
  rw [hre]
  have hm := Int.mul_le_mul_of_nonneg_left (hg (f7Add n x h) (f7Add_lt n x h)) (int_sq_nonneg (g x))
  have hx1 := hg x hx
  omega

/-- **EXACT SHARP CONSTANT-1 BOUNDED 5-AP `U^4` GENERALIZED VON NEUMANN ON `F_7^n`**:
    `T5_f7 n f0 f1 f2 f3 f4 ^ 16 <= 7^(27*n) * U4_f7 n f0`! -/
theorem f7_5ap_u4_gvn_bounded (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int)
    (h1 : ∀ x, x < 7 ^ n → f1 x * f1 x <= 1) (h2 : ∀ x, x < 7 ^ n → f2 x * f2 x <= 1)
    (h3 : ∀ x, x < 7 ^ n → f3 x * f3 x <= 1) (h4 : ∀ x, x < 7 ^ n → f4 x * f4 x <= 1) :
    (T5_f7 n f0 f1 f2 f3 f4) ^ 16 <= (7 ^ (27 * n) : Int) * U4_f7 n f0 := by
  let M := 7 ^ n
  have hM_cast : (M : Int) = (7 ^ n : Int) := by
    dsimp only [M]
    rw [Int.natCast_pow]
    rfl
  let S1 := intFinSum (fun k1 => intFinSum (fun x => intFinSum (fun d =>
    d1_7 n f0 (f7Scale 4 n k1) x * d1_7 n f1 (f7Scale 3 n k1) (f7Add n x d) *
    d1_7 n f2 (f7Scale 2 n k1) (f7Add n x (f7Scale 2 n d)) *
    d1_7 n f3 k1 (f7Add n x (f7Scale 3 n d))) M) M) M
  let S2 := intFinSum (fun k1 => intFinSum (fun k2 => intFinSum (fun x => intFinSum (fun d =>
    d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
    d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
    d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M) M
  let P0 : Nat → Nat → Nat → Int := fun k1 k2 k3 =>
    intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) (f7Scale 2 n k3) x) M
  let P1 : Nat → Nat → Nat → Int := fun k1 k2 k3 =>
    intFinSum (fun u => d3_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) k3 u) M
  let S3 := intFinSum (fun k1 => intFinSum (fun k2 => intFinSum (fun k3 => P0 k1 k2 k3 * P1 k1 k2 k3) M) M) M
  have hst1 : T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4 <= (M : Int) * S1 :=
    f7_step_elim_4 n f0 f1 f2 f3 f4 h4
  have hst2 : S1 * S1 <= (M : Int) * (M : Int) * S2 := by
    have hc := int_cs_1d_const (fun k1 => intFinSum (fun x => intFinSum (fun d =>
      d1_7 n f0 (f7Scale 4 n k1) x * d1_7 n f1 (f7Scale 3 n k1) (f7Add n x d) *
      d1_7 n f2 (f7Scale 2 n k1) (f7Add n x (f7Scale 2 n d)) *
      d1_7 n f3 k1 (f7Add n x (f7Scale 3 n d))) M) M) M
    have hin : ∀ k1, k1 < M →
        (intFinSum (fun x => intFinSum (fun d =>
          d1_7 n f0 (f7Scale 4 n k1) x * d1_7 n f1 (f7Scale 3 n k1) (f7Add n x d) *
          d1_7 n f2 (f7Scale 2 n k1) (f7Add n x (f7Scale 2 n d)) *
          d1_7 n f3 k1 (f7Add n x (f7Scale 3 n d))) M) M) *
        (intFinSum (fun x => intFinSum (fun d =>
          d1_7 n f0 (f7Scale 4 n k1) x * d1_7 n f1 (f7Scale 3 n k1) (f7Add n x d) *
          d1_7 n f2 (f7Scale 2 n k1) (f7Add n x (f7Scale 2 n d)) *
          d1_7 n f3 k1 (f7Add n x (f7Scale 3 n d))) M) M) <=
        (M : Int) * intFinSum (fun k2 => intFinSum (fun x => intFinSum (fun d =>
          d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
          d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
          d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M := fun k1 _ =>
      f7_step_elim_3 n (d1_7 n f0 (f7Scale 4 n k1)) (d1_7 n f1 (f7Scale 3 n k1))
        (d1_7 n f2 (f7Scale 2 n k1)) (d1_7 n f3 k1) (d1_sq_le_1 n f3 k1 h3)
    have hs := intFinSum_mono M hin
    rw [intFinSum_mul_left] at hs
    have hcomb := Int.le_trans hc (Int.mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg M))
    have hre : (M : Int) * ((M : Int) * S2) = (M : Int) * (M : Int) * S2 := by grind
    rw [hre] at hcomb
    exact hcomb
  have hst3 : S2 * S2 <= (M : Int) * (M : Int) * (M : Int) * S3 := by
    have hc1 := int_cs_1d_const (fun k1 => intFinSum (fun k2 => intFinSum (fun x => intFinSum (fun d =>
      d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
      d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
      d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M) M
    have hin1 : ∀ k1, k1 < M →
        (intFinSum (fun k2 => intFinSum (fun x => intFinSum (fun d =>
          d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
          d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
          d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M) *
        (intFinSum (fun k2 => intFinSum (fun x => intFinSum (fun d =>
          d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
          d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
          d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M) <=
        (M : Int) * (M : Int) * intFinSum (fun k2 => intFinSum (fun k3 => P0 k1 k2 k3 * P1 k1 k2 k3) M) M := by
      intro k1 _
      have hc2 := int_cs_1d_const (fun k2 => intFinSum (fun x => intFinSum (fun d =>
        d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
        d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
        d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) M
      have hin2 : ∀ k2, k2 < M →
          (intFinSum (fun x => intFinSum (fun d =>
            d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
            d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
            d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) *
          (intFinSum (fun x => intFinSum (fun d =>
            d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) x *
            d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) (f7Add n x d) *
            d2_7 n f2 (f7Scale 2 n k1) k2 (f7Add n x (f7Scale 2 n d))) M) M) <=
          (M : Int) * intFinSum (fun k3 => P0 k1 k2 k3 * P1 k1 k2 k3) M := fun k2 _ =>
        f7_step_elim_2 n
          (d2_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2))
          (d2_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2))
          (d2_7 n f2 (f7Scale 2 n k1) k2)
          (d1_sq_le_1 n (d1_7 n f2 (f7Scale 2 n k1)) k2 (d1_sq_le_1 n f2 (f7Scale 2 n k1) h2))
      have hs2 := intFinSum_mono M hin2
      rw [intFinSum_mul_left] at hs2
      have hcomb := Int.le_trans hc2 (Int.mul_le_mul_of_nonneg_left hs2 (Int.natCast_nonneg M))
      have hre : (M : Int) * ((M : Int) * intFinSum (fun k2 => intFinSum (fun k3 => P0 k1 k2 k3 * P1 k1 k2 k3) M) M) =
                 (M : Int) * (M : Int) * intFinSum (fun k2 => intFinSum (fun k3 => P0 k1 k2 k3 * P1 k1 k2 k3) M) M := by grind
      rw [hre] at hcomb
      exact hcomb
    have hs1 := intFinSum_mono M hin1
    rw [intFinSum_mul_left] at hs1
    have hcomb := Int.le_trans hc1 (Int.mul_le_mul_of_nonneg_left hs1 (Int.natCast_nonneg M))
    have hre : (M : Int) * ((M : Int) * (M : Int) * S3) = (M : Int) * (M : Int) * (M : Int) * S3 := by grind
    rw [hre] at hcomb
    exact hcomb
  have hst4 : S3 * S3 <= (7 ^ (5 * n) : Int) * U4_f7 n f0 := by
    have hcs := int_cs_3d P0 P1 M
    have hP0 : intFinSum (fun k1 => intFinSum (fun k2 => intFinSum (fun k3 => P0 k1 k2 k3 * P0 k1 k2 k3) M) M) M =
               U4_f7 n f0 := by
      dsimp only [P0]
      unfold U4_f7
      dsimp only
      have hb3 : ∀ k1 k2, k1 < M → k2 < M →
          intFinSum (fun k3 => intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) (f7Scale 2 n k3) x) M *
                               intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) (f7Scale 2 n k3) x) M) M =
          intFinSum (fun j3 => intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M *
                               intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M) M :=
        fun k1 k2 _ _ => intFinSum_f7Scale_bijective 2 (Or.inr (Or.inl rfl)) n (fun j3 =>
          intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M *
          intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M)
      rw [intFinSum_congr M (fun k1 hk1 => intFinSum_congr M (fun k2 hk2 => hb3 k1 k2 hk1 hk2))]
      have hb2 : ∀ k1, k1 < M →
          intFinSum (fun k2 => intFinSum (fun j3 =>
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M *
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) (f7Scale 3 n k2) j3 x) M) M) M =
          intFinSum (fun j2 => intFinSum (fun j3 =>
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) j2 j3 x) M *
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) j2 j3 x) M) M) M :=
        fun k1 _ => intFinSum_f7Scale_bijective 3 (Or.inr (Or.inr (Or.inl rfl))) n (fun j2 =>
          intFinSum (fun j3 =>
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) j2 j3 x) M *
            intFinSum (fun x => d3_7 n f0 (f7Scale 4 n k1) j2 j3 x) M) M)
      rw [intFinSum_congr M hb2]
      exact intFinSum_f7Scale_bijective 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) n (fun j1 =>
        intFinSum (fun j2 => intFinSum (fun j3 =>
          intFinSum (fun x => d3_7 n f0 j1 j2 j3 x) M *
          intFinSum (fun x => d3_7 n f0 j1 j2 j3 x) M) M) M)
    have hP1 : intFinSum (fun k1 => intFinSum (fun k2 => intFinSum (fun k3 => P1 k1 k2 k3 * P1 k1 k2 k3) M) M) M <=
               (7 ^ (5 * n) : Int) := by
      have hpt : ∀ k1 k2 k3, k1 < M → k2 < M → k3 < M →
          P1 k1 k2 k3 * P1 k1 k2 k3 <= (M : Int) * (M : Int) := by
        intro k1 k2 k3 _ _ _
        dsimp only [P1]
        have hcs1 := int_cs_1d_const (fun u => d3_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) k3 u) M
        have hbd : ∀ u, u < M →
            d3_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) k3 u *
            d3_7 n f1 (f7Scale 3 n k1) (f7Scale 2 n k2) k3 u <= 1 :=
          d1_sq_le_1 n _ k3 (d1_sq_le_1 n _ (f7Scale 2 n k2) (d1_sq_le_1 n f1 (f7Scale 3 n k1) h1))
        have hs := intFinSum_mono M hbd
        rw [intFinSum_const, Int.mul_one] at hs
        exact Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg M))
      have hs := intFinSum_mono M (fun k1 hk1 =>
        intFinSum_mono M (fun k2 hk2 =>
          intFinSum_mono M (fun k3 hk3 => hpt k1 k2 k3 hk1 hk2 hk3)))
      simp only [intFinSum_const] at hs
      have hp5 : (M : Int) * ((M : Int) * ((M : Int) * ((M : Int) * (M : Int)))) = (7 ^ (5 * n) : Int) := by
        rw [hM_cast]
        have h5 : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) =
                  (7 ^ (5 * n) : Int) := by
          rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
          congr 1
          omega
        grind
      rw [hp5] at hs
      exact hs
    rw [hP0] at hcs
    have hU4_nn : 0 <= U4_f7 n f0 :=
      intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ =>
        intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)))
    have hres := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hP1 hU4_nn)
    rw [Int.mul_comm (U4_f7 n f0)] at hres
    exact hres
  -- Combine Steps 1..4: `T5^16 <= M^8 * M^8 * M^6 * M^5 * U4 = 7^(27*n) * U4`!
  have hM6_nn : (0 : Int) <= ((M : Int) * (M : Int) * (M : Int)) * ((M : Int) * (M : Int) * (M : Int)) :=
    int_sq_nonneg _
  have hM8_nn : (0 : Int) <= (((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
                             (((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) :=
    int_sq_nonneg _
  have h34 : (S2 * S2) * (S2 * S2) <= (7 ^ (11 * n) : Int) * U4_f7 n f0 := by
    have hsq := int_sq_le_sq (int_sq_nonneg S2) hst3
    have hre : ((M : Int) * (M : Int) * (M : Int) * S3) * ((M : Int) * (M : Int) * (M : Int) * S3) =
               (((M : Int) * (M : Int) * (M : Int)) * ((M : Int) * (M : Int) * (M : Int))) * (S3 * S3) := by grind
    rw [hre] at hsq
    have hc := Int.le_trans hsq (Int.mul_le_mul_of_nonneg_left hst4 hM6_nn)
    have hp11 : (((M : Int) * (M : Int) * (M : Int)) * ((M : Int) * (M : Int) * (M : Int))) * (7 ^ (5 * n) : Int) =
                (7 ^ (11 * n) : Int) := by
      rw [hM_cast]
      have h3p : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (3 * n) : Int) := by
        rw [← Int.pow_add, ← Int.pow_add]
        congr 1
        omega
      rw [h3p, ← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    rw [← Int.mul_assoc _ (7 ^ (5 * n) : Int) (U4_f7 n f0), hp11] at hc
    exact hc
  have h234 : ((S1 * S1) * (S1 * S1)) * ((S1 * S1) * (S1 * S1)) <= (7 ^ (19 * n) : Int) * U4_f7 n f0 := by
    have hsq1 := int_sq_le_sq (int_sq_nonneg S1) hst2
    have hsq2 := int_sq_le_sq (int_sq_nonneg _) hsq1
    have hre : (((M : Int) * (M : Int) * S2) * ((M : Int) * (M : Int) * S2)) *
               (((M : Int) * (M : Int) * S2) * ((M : Int) * (M : Int) * S2)) =
               ((((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
                (((M : Int) * (M : Int)) * ((M : Int) * (M : Int)))) * ((S2 * S2) * (S2 * S2)) := by grind
    rw [hre] at hsq2
    have hc := Int.le_trans hsq2 (Int.mul_le_mul_of_nonneg_left h34 hM8_nn)
    have hp19 : ((((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
                 (((M : Int) * (M : Int)) * ((M : Int) * (M : Int)))) * (7 ^ (11 * n) : Int) =
                (7 ^ (19 * n) : Int) := by
      rw [hM_cast]
      have h2p : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
        rw [← Int.pow_add]
        congr 1
        omega
      have h4p : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (4 * n) : Int) := by
        rw [← Int.pow_add]
        congr 1
        omega
      rw [h2p, h4p, ← Int.pow_add, ← Int.pow_add]
      congr 1
      omega
    rw [← Int.mul_assoc _ (7 ^ (11 * n) : Int) (U4_f7 n f0), hp19] at hc
    exact hc
  have h1a := int_sq_le_sq (int_sq_nonneg (T5_f7 n f0 f1 f2 f3 f4)) hst1
  have h1b := int_sq_le_sq (int_sq_nonneg _) h1a
  have h1c := int_sq_le_sq (int_sq_nonneg _) h1b
  have hre1 : ((((M : Int) * S1) * ((M : Int) * S1)) * (((M : Int) * S1) * ((M : Int) * S1))) *
              ((((M : Int) * S1) * ((M : Int) * S1)) * (((M : Int) * S1) * ((M : Int) * S1))) =
              ((((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
               (((M : Int) * (M : Int)) * ((M : Int) * (M : Int)))) *
              (((S1 * S1) * (S1 * S1)) * ((S1 * S1) * (S1 * S1))) := by grind
  rw [hre1] at h1c
  have hfin := Int.le_trans h1c (Int.mul_le_mul_of_nonneg_left h234 hM8_nn)
  have hp27 : ((((M : Int) * (M : Int)) * ((M : Int) * (M : Int))) *
               (((M : Int) * (M : Int)) * ((M : Int) * (M : Int)))) * (7 ^ (19 * n) : Int) =
              (7 ^ (27 * n) : Int) := by
    rw [hM_cast]
    have h2p : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    have h4p : (7 ^ (2 * n) : Int) * (7 ^ (2 * n) : Int) = (7 ^ (4 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [h2p, h4p, ← Int.pow_add, ← Int.pow_add]
    congr 1
    omega
  have hL16 : (T5_f7 n f0 f1 f2 f3 f4) ^ 16 =
      (((T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4) *
        (T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4)) *
       ((T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4) *
        (T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4))) *
      (((T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4) *
        (T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4)) *
       ((T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4) *
        (T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4))) := by grind
  rw [hL16]
  rw [← Int.mul_assoc _ (7 ^ (19 * n) : Int) (U4_f7 n f0), hp27] at hfin
  exact hfin

/-- **MAIN M04 THEOREM 1A (EXACT HOMOGENEOUS 5-AP ⇒ `U^4` LOWER BOUND ON `F_7^n`)**:
    `(7^(3*n) * T5(A) - |A|^5)^16 <= 43046721 * 7^(59*n) * U4_f7 n f` (`7^(80*n)` homogeneity on both sides!) -/
theorem f7_5ap_to_u4_exact_lb (n : Nat) (A : Nat → Bool) :
    let M := (7 ^ n : Int)
    let a := card7 n A
    let f : Nat → Int := fun x => M * indInt (A x) - a
    ((7 ^ (3 * n) : Int) * T5_set7 n A - a ^ 5) ^ 16 <= 43046721 * (7 ^ (59 * n) : Int) * U4_f7 n f := by
  dsimp only
  let M := (7 ^ n : Int)
  let a := card7 n A
  let g : Nat → Int := fun x => indInt (A x)
  let f : Nat → Int := fun x => M * g x - a
  have hM_cast : ((7 ^ n : Nat) : Int) = M := by
    dsimp only [M]
    rw [Int.natCast_pow]
    rfl
  have hid := f7_5ap_balanced_3term_identity n A
  dsimp only at hid
  have hpow3 : M * M * M = (7 ^ (3 * n) : Int) := by
    dsimp only [M]
    rw [← Int.pow_add, ← Int.pow_add]
    congr 1
    omega
  rw [← hpow3, hid]
  have hbdA : ∀ x, x < 7 ^ n → g x * g x <= 1 := fun x _ => by
    dsimp only [g]
    cases A x <;> decide
  have hbd1 : ∀ x, x < 7 ^ n → (1 : Int) * 1 <= 1 := fun _ _ => by omega
  have hgvn1 := f7_5ap_u4_gvn_bounded n f g g g g hbdA hbdA hbdA hbdA
  have hgvn2 := f7_5ap_u4_gvn_bounded n f g g g (fun _ => 1) hbdA hbdA hbdA hbd1
  have hgvn3 := f7_5ap_u4_gvn_bounded n f g g (fun _ => 1) (fun _ => 1) hbdA hbdA hbd1 hbd1
  have ha_nn : 0 <= a := intFinSum_nonneg (7 ^ n) (fun x _ => by cases A x <;> decide)
  have ha_le : a <= M := by
    have h1 := intFinSum_mono (7 ^ n) (fun x _ => by cases A x <;> decide : ∀ x, x < 7 ^ n → indInt (A x) <= 1)
    rw [intFinSum_const, Int.mul_one, hM_cast] at h1
    exact h1
  have ha16_le : a ^ 16 <= M ^ 16 := by
    have s2 := int_sq_le_sq ha_nn ha_le
    have s4 := int_sq_le_sq (int_sq_nonneg _) s2
    have s8 := int_sq_le_sq (int_sq_nonneg _) s4
    have s16 := int_sq_le_sq (int_sq_nonneg _) s8
    have hl : a ^ 16 = (((a * a) * (a * a)) * ((a * a) * (a * a))) *
                       (((a * a) * (a * a)) * ((a * a) * (a * a))) := by grind
    have hr : M ^ 16 = (((M * M) * (M * M)) * ((M * M) * (M * M))) *
                       (((M * M) * (M * M)) * ((M * M) * (M * M))) := by grind
    rw [hl, hr]
    exact s16
  have hM16_nn : 0 <= M ^ 16 := by
    have hre : M ^ 16 = (((M * M) * (M * M)) * ((M * M) * (M * M))) *
                        (((M * M) * (M * M)) * ((M * M) * (M * M))) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have ha16_nn : 0 <= a ^ 16 := by
    have hre : a ^ 16 = (((a * a) * (a * a)) * ((a * a) * (a * a))) *
                        (((a * a) * (a * a)) * ((a * a) * (a * a))) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have hM32_nn : 0 <= (M * M) ^ 16 := by rw [Int.mul_pow]; exact Int.mul_nonneg hM16_nn hM16_nn
  have haM16_nn : 0 <= (a * M) ^ 16 := by rw [Int.mul_pow]; exact Int.mul_nonneg ha16_nn hM16_nn
  have ha32_nn : 0 <= (a * a) ^ 16 := by rw [Int.mul_pow]; exact Int.mul_nonneg ha16_nn ha16_nn
  have hU4_nn : 0 <= U4_f7 n f :=
    intFinSum_nonneg (7 ^ n) (fun _ _ => intFinSum_nonneg (7 ^ n) (fun _ _ =>
      intFinSum_nonneg (7 ^ n) (fun _ _ => int_sq_nonneg _)))
  have h7_27_nn : (0 : Int) <= (7 ^ (27 * n) : Int) := by
    have hcast : ((7 ^ (27 * n) : Nat) : Int) = (7 ^ (27 * n) : Int) := by
      rw [Int.natCast_pow]
      rfl
    rw [← hcast]
    exact Int.natCast_nonneg _
  have hpow59 : (M * M) ^ 16 * (7 ^ (27 * n) : Int) = (7 ^ (59 * n) : Int) := by
    dsimp only [M]
    rw [Int.mul_pow]
    have h16 : (7 ^ n : Int) ^ 16 = (7 ^ (16 * n) : Int) := by
      rw [← Int.pow_mul]
      congr 1
      omega
    rw [h16, ← Int.pow_add, ← Int.pow_add]
    congr 1
    omega
  have haM_le : (a * M) ^ 16 <= (M * M) ^ 16 := by
    rw [Int.mul_pow, Int.mul_pow]
    exact Int.mul_le_mul_of_nonneg_right ha16_le hM16_nn
  have ha2_le : (a * a) ^ 16 <= (M * M) ^ 16 := by
    rw [Int.mul_pow, Int.mul_pow]
    exact Int.mul_le_mul ha16_le ha16_le ha16_nn hM16_nn
  have ht1 : ((M * M) * T5_f7 n f g g g g) ^ 16 <= (7 ^ (59 * n) : Int) * U4_f7 n f := by
    rw [Int.mul_pow, ← hpow59, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hgvn1 hM32_nn
  have ht2 : ((a * M) * T5_f7 n f g g g (fun _ => 1)) ^ 16 <= (7 ^ (59 * n) : Int) * U4_f7 n f := by
    rw [Int.mul_pow, ← hpow59, Int.mul_assoc]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hgvn2 haM16_nn)
      (Int.mul_le_mul_of_nonneg_right haM_le (Int.mul_nonneg h7_27_nn hU4_nn))
  have ht3 : ((a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1)) ^ 16 <= (7 ^ (59 * n) : Int) * U4_f7 n f := by
    rw [Int.mul_pow, ← hpow59, Int.mul_assoc]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hgvn3 ha32_nn)
      (Int.mul_le_mul_of_nonneg_right ha2_le (Int.mul_nonneg h7_27_nn hU4_nn))
  have h16 := int_sum3_pow16_le
    ((M * M) * T5_f7 n f g g g g)
    ((a * M) * T5_f7 n f g g g (fun _ => 1))
    ((a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1))
  have hbound : 14348907 * (((M * M) * T5_f7 n f g g g g) ^ 16 +
      ((a * M) * T5_f7 n f g g g (fun _ => 1)) ^ 16 +
      ((a * a) * T5_f7 n f g g (fun _ => 1) (fun _ => 1)) ^ 16) <=
      43046721 * (7 ^ (59 * n) : Int) * U4_f7 n f := by
    have hre : 43046721 * (7 ^ (59 * n) : Int) * U4_f7 n f =
               14348907 * (3 * ((7 ^ (59 * n) : Int) * U4_f7 n f)) := by grind
    rw [hre]
    omega
  exact Int.le_trans h16 hbound

/-- **MAIN M04 THEOREM 1B (5-AP-FREE COROLLARY ON `F_7^n`)**: -/
theorem f7_5ap_free_implies_u4_lb (n : Nat) (A : Nat → Bool) (hfree : T5_set7 n A = card7 n A) :
    let a := card7 n A
    let f : Nat → Int := fun x => (7 ^ n : Int) * indInt (A x) - a
    (a ^ 5 - (7 ^ (3 * n) : Int) * a) ^ 16 <= 43046721 * (7 ^ (59 * n) : Int) * U4_f7 n f := by
  dsimp only
  have h := f7_5ap_to_u4_exact_lb n A
  dsimp only at h
  rw [hfree] at h
  have hneg : (card7 n A ^ 5 - (7 ^ (3 * n) : Int) * card7 n A) ^ 16 =
              ((7 ^ (3 * n) : Int) * card7 n A - card7 n A ^ 5) ^ 16 := by grind
  rw [hneg]
  exact h

/-! ### Part 3: Constant-49 `Z[ζ_7]` Level-Set Discrepancy Extraction on `F_7^n` -/

structure Cyc7 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  deriving DecidableEq

namespace Cyc7

def zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0⟩

def add (u v : Cyc7) : Cyc7 :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3, u.a4 + v.a4, u.a5 + v.a5⟩

def scaleZeta7 (c : Int) (r : Nat) : Cyc7 :=
  match r % 7 with
  | 0 => ⟨c, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, c, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, c, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, c, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, c, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, c⟩
  | _ => ⟨-c, -c, -c, -c, -c, -c⟩

/-- Exact embedding squared-norm sum `N7(u) = ∑_{k=1}^6 |u(ζ_7^k)|^2 = 7*∑u_i^2 - (∑u_i)^2`! -/
def N7 (u : Cyc7) : Int :=
  7 * (u.a0 * u.a0 + u.a1 * u.a1 + u.a2 * u.a2 + u.a3 * u.a3 + u.a4 * u.a4 + u.a5 * u.a5) -
  (u.a0 + u.a1 + u.a2 + u.a3 + u.a4 + u.a5) * (u.a0 + u.a1 + u.a2 + u.a3 + u.a4 + u.a5)

end Cyc7

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

def bucketDiscrep7 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if P x % 7 = r then (7 ^ n : Int) * indInt (A x) - card7 n A else 0) (7 ^ n)

def cubicCorr7 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.scaleZeta7 ((7 ^ n : Int) * indInt (A x) - card7 n A) (P x)) (7 ^ n)

private theorem exists_max7 (v : Nat → Int) :
    ∃ r, r < 7 ∧ ∀ j, j < 7 → v j <= v r := by
  have hstep : ∀ k, 0 < k → ∃ r, r < k ∧ ∀ j, j < k → v j <= v r := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        exact ⟨0, by omega, fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          exact Int.le_refl _⟩
      · obtain ⟨r, hr, hmax⟩ := ih (by omega)
        by_cases hcmp : v r <= v m
        · exact ⟨m, by omega, fun j hj => by
            by_cases hjm : j = m
            · subst hjm
              exact Int.le_refl _
            · exact Int.le_trans (hmax j (by omega)) hcmp⟩
        · exact ⟨r, by omega, fun j hj => by
            by_cases hjm : j = m
            · subst hjm
              omega
            · exact hmax j (by omega)⟩
  exact hstep 7 (by omega)

/-- **MAIN M04 THEOREM 2 (CONSTANT-49 `Z[ζ_7]` LEVEL-SET DISCREPANCY EXTRACTION ON `F_7^n`)**:
    1. Exact Zero-Sum Norm Identity: `N7(cubicCorr7 n A P) = 7 * ∑_{r<7} Δ_r^2`!
    2. Explicit Level-Set Discrepancy Bound: `∃ r < 7, N7(cubicCorr7 n A P) <= 49 * Δ_r^2`! -/
theorem f7_cubic_corr_implies_levelset_increment (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    Cyc7.N7 (cubicCorr7 n A P) =
      7 * (bucketDiscrep7 n A P 0 * bucketDiscrep7 n A P 0 + bucketDiscrep7 n A P 1 * bucketDiscrep7 n A P 1 +
           bucketDiscrep7 n A P 2 * bucketDiscrep7 n A P 2 + bucketDiscrep7 n A P 3 * bucketDiscrep7 n A P 3 +
           bucketDiscrep7 n A P 4 * bucketDiscrep7 n A P 4 + bucketDiscrep7 n A P 5 * bucketDiscrep7 n A P 5 +
           bucketDiscrep7 n A P 6 * bucketDiscrep7 n A P 6) ∧
    ∃ r, r < 7 ∧ Cyc7.N7 (cubicCorr7 n A P) <= 49 * (bucketDiscrep7 n A P r * bucketDiscrep7 n A P r) := by
  let f : Nat → Int := fun x => (7 ^ n : Int) * indInt (A x) - card7 n A
  have hbucket : ∀ k, c7FinSum (fun x => Cyc7.scaleZeta7 (f x) (P x)) k =
      ⟨intFinSum (fun x => if P x % 7 = 0 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k,
       intFinSum (fun x => if P x % 7 = 1 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k,
       intFinSum (fun x => if P x % 7 = 2 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k,
       intFinSum (fun x => if P x % 7 = 3 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k,
       intFinSum (fun x => if P x % 7 = 4 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k,
       intFinSum (fun x => if P x % 7 = 5 then f x else 0) k - intFinSum (fun x => if P x % 7 = 6 then f x else 0) k⟩ := by
    intro k
    induction k with
    | zero => simp [c7FinSum, intFinSum, Cyc7.zero]
    | succ q ih =>
      simp only [c7FinSum]
      rw [ih]
      simp only [intFinSum, Cyc7.add, Cyc7.scaleZeta7]
      have hm : P q % 7 = 0 ∨ P q % 7 = 1 ∨ P q % 7 = 2 ∨ P q % 7 = 3 ∨
                P q % 7 = 4 ∨ P q % 7 = 5 ∨ P q % 7 = 6 := by omega
      match hm with
      | Or.inl h => rw [h]; simp; omega
      | Or.inr (Or.inl h) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inl h)) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => rw [h]; simp; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) =>
        rw [h]
        simp
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hsum0 : bucketDiscrep7 n A P 0 + bucketDiscrep7 n A P 1 + bucketDiscrep7 n A P 2 + bucketDiscrep7 n A P 3 +
               bucketDiscrep7 n A P 4 + bucketDiscrep7 n A P 5 + bucketDiscrep7 n A P 6 = 0 := by
    unfold bucketDiscrep7
    rw [← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
    have hpt : ∀ x, x < 7 ^ n →
        (if P x % 7 = 0 then f x else 0) + (if P x % 7 = 1 then f x else 0) + (if P x % 7 = 2 then f x else 0) +
        (if P x % 7 = 3 then f x else 0) + (if P x % 7 = 4 then f x else 0) + (if P x % 7 = 5 then f x else 0) +
        (if P x % 7 = 6 then f x else 0) = f x := by
      intro x _
      have hm : P x % 7 = 0 ∨ P x % 7 = 1 ∨ P x % 7 = 2 ∨ P x % 7 = 3 ∨
                P x % 7 = 4 ∨ P x % 7 = 5 ∨ P x % 7 = 6 := by omega
      match hm with
      | Or.inl h => rw [h]; simp
      | Or.inr (Or.inl h) => rw [h]; simp
      | Or.inr (Or.inr (Or.inl h)) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) => rw [h]; simp
    rw [intFinSum_congr (7 ^ n) hpt]
    dsimp only [f]
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
    have hM_cast : ((7 ^ n : Nat) : Int) = (7 ^ n : Int) := by
      rw [Int.natCast_pow]
      rfl
    rw [hM_cast]
    unfold card7
    grind
  have hnorm : Cyc7.N7 (cubicCorr7 n A P) =
      7 * (bucketDiscrep7 n A P 0 * bucketDiscrep7 n A P 0 + bucketDiscrep7 n A P 1 * bucketDiscrep7 n A P 1 +
           bucketDiscrep7 n A P 2 * bucketDiscrep7 n A P 2 + bucketDiscrep7 n A P 3 * bucketDiscrep7 n A P 3 +
           bucketDiscrep7 n A P 4 * bucketDiscrep7 n A P 4 + bucketDiscrep7 n A P 5 * bucketDiscrep7 n A P 5 +
           bucketDiscrep7 n A P 6 * bucketDiscrep7 n A P 6) := by
    have hq : cubicCorr7 n A P = c7FinSum (fun x => Cyc7.scaleZeta7 (f x) (P x)) (7 ^ n) := rfl
    rw [hq, hbucket (7 ^ n)]
    unfold Cyc7.N7 bucketDiscrep7
    dsimp only
    unfold bucketDiscrep7 at hsum0
    grind
  refine ⟨hnorm, ?_⟩
  let v : Nat → Int := fun r => bucketDiscrep7 n A P r * bucketDiscrep7 n A P r
  obtain ⟨r, hr, hmax⟩ := exists_max7 v
  have h0 := hmax 0 (by omega)
  have h1 := hmax 1 (by omega)
  have h2 := hmax 2 (by omega)
  have h3 := hmax 3 (by omega)
  have h4 := hmax 4 (by omega)
  have h5 := hmax 5 (by omega)
  have h6 := hmax 6 (by omega)
  dsimp only [v] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨r, hr, by rw [hnorm]; omega⟩

/-! ### Part 4: Supplementary Non-Vacuity, Sharpness & Constant-42 Refinement -/

/-- Exact non-vacuity and sharpness of `f7_5ap_u4_gvn_bounded`: for every `n : Nat`,
    the constant-1 functions satisfy all four 1-boundedness hypotheses and attain exact equality. -/
theorem nonvacuity_f7_5ap_u4_gvn_bounded (n : Nat) :
    (∀ x, x < 7 ^ n → (1 : Int) * 1 <= 1) ∧
    (T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)) ^ 16 =
      (7 ^ (27 * n) : Int) * U4_f7 n (fun _ => 1) := by
  refine ⟨fun _ _ => by omega, ?_⟩
  have hcast : ((7 ^ n : Nat) : Int) = (7 ^ n : Int) := by
    rw [Int.natCast_pow]
    rfl
  have hT : T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
      (7 ^ n : Int) * (7 ^ n : Int) := by
    unfold T5_f7
    simp only [Int.mul_one, intFinSum_const, hcast]
  have hU : U4_f7 n (fun _ => 1) = (7 ^ (5 * n) : Int) := by
    unfold U4_f7 d3_7 d2_7 d1_7
    simp only [Int.mul_one, intFinSum_const, hcast]
    have h5 : (7 ^ n : Int) * ((7 ^ n : Int) * ((7 ^ n : Int) * ((7 ^ n : Int) * (7 ^ n : Int)))) =
              (7 ^ (5 * n) : Int) := by
      have hlin : (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) * (7 ^ n : Int) =
                  (7 ^ (5 * n) : Int) := by
        rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
        congr 1
        omega
      grind
    exact h5
  rw [hT, hU]
  have hL : ((7 ^ n : Int) * (7 ^ n : Int)) ^ 16 = (7 ^ (32 * n) : Int) := by
    have h2 : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
      rw [← Int.pow_add]
      congr 1
      omega
    rw [h2, ← Int.pow_mul]
    congr 1
    omega
  have hR : (7 ^ (27 * n) : Int) * (7 ^ (5 * n) : Int) = (7 ^ (32 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  rw [hL, hR]

/-- Non-vacuity of `f7_5ap_free_implies_u4_lb`: the 4-element subset `{0, 1, 2, 3} ⊂ F_7`
    is 5-AP-free (`T5_set7 1 A = card7 1 A = 4`) and yields a strictly positive lower bound
    on `U4_f7 1 f`. -/
theorem nonvacuity_f7_5ap_free_implies_u4_lb :
    ∃ (n : Nat) (A : Nat → Bool),
      T5_set7 n A = card7 n A ∧
      0 < card7 n A ∧
      0 < (card7 n A ^ 5 - (7 ^ (3 * n) : Int) * card7 n A) ^ 16 ∧
      0 < U4_f7 n (fun x => (7 ^ n : Int) * indInt (A x) - card7 n A) := by
  let A : Nat → Bool := fun x => decide (x < 4)
  refine ⟨1, A, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · have hfree : T5_set7 1 A = card7 1 A := by decide
    have hlb := f7_5ap_free_implies_u4_lb 1 A hfree
    dsimp only at hlb
    have hpos : (0 : Int) < (card7 1 A ^ 5 - (7 ^ (3 * 1) : Int) * card7 1 A) ^ 16 := by decide
    have hcoeff : (0 : Int) < 43046721 * (7 ^ (59 * 1) : Int) := by decide
    by_cases hU : 0 < U4_f7 1 (fun x => (7 ^ 1 : Int) * indInt (A x) - card7 1 A)
    · exact hU
    · exfalso
      have hU_le : U4_f7 1 (fun x => (7 ^ 1 : Int) * indInt (A x) - card7 1 A) <= 0 := by omega
      have hmul : 43046721 * (7 ^ (59 * 1) : Int) *
          U4_f7 1 (fun x => (7 ^ 1 : Int) * indInt (A x) - card7 1 A) <= 0 := by
        have hneg := Int.mul_le_mul_of_nonneg_left hU_le (by omega : (0 : Int) <= 43046721 * (7 ^ (59 * 1) : Int))
        simp only [Int.mul_zero] at hneg
        exact hneg
      omega

/-- Exact sharp zero-sum 7-tuple inequality: if `z0 + ... + z6 = 0` and `-M <= z_i <= M` (`0 <= M`),
    then `∑ z_i^2 <= 6 * M^2` (sharp because 7 is odd). -/
theorem zero_sum7_sq_le_6_max (z0 z1 z2 z3 z4 z5 z6 M : Int)
    (hsum : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 0)
    (hM : 0 <= M)
    (h0 : -M <= z0 ∧ z0 <= M) (h1 : -M <= z1 ∧ z1 <= M) (h2 : -M <= z2 ∧ z2 <= M)
    (h3 : -M <= z3 ∧ z3 <= M) (h4 : -M <= z4 ∧ z4 <= M) (h5 : -M <= z5 ∧ z5 <= M)
    (h6 : -M <= z6 ∧ z6 <= M) :
    z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3 + z4 * z4 + z5 * z5 + z6 * z6 <= 6 * (M * M) := by
  let pos : Int → Int := fun z => if 0 < z then z else 0
  let neg : Int → Int := fun z => if z < 0 then -z else 0
  let pind : Int → Int := fun z => if 0 < z then 1 else 0
  let nind : Int → Int := fun z => if z < 0 then 1 else 0
  have hdec : ∀ z : Int, z = pos z - neg z := fun z => by
    dsimp only [pos, neg]
    split <;> split <;> omega
  have hpbd : ∀ z : Int, -M <= z ∧ z <= M → pos z <= M * pind z := fun z hz => by
    dsimp only [pos, pind]
    split <;> simp <;> omega
  have hnbd : ∀ z : Int, -M <= z ∧ z <= M → neg z <= M * nind z := fun z hz => by
    dsimp only [neg, nind]
    split <;> simp <;> omega
  have hind : ∀ z : Int, pind z + nind z <= 1 := fun z => by
    dsimp only [pind, nind]
    split <;> split <;> omega
  have hsq : ∀ z : Int, -M <= z ∧ z <= M → z * z <= M * (pos z + neg z) := fun z hz => by
    dsimp only [pos, neg]
    by_cases hgt : 0 < z
    · have hnotlt : ¬ z < 0 := by omega
      simp only [hgt, hnotlt, ite_true, ite_false, Int.add_zero]
      exact Int.mul_le_mul_of_nonneg_right hz.2 (by omega : 0 <= z)
    · by_cases hlt : z < 0
      · simp only [hgt, hlt, ite_true, ite_false, Int.zero_add]
        have hmul := Int.mul_le_mul_of_nonneg_right (by omega : -z <= M) (by omega : 0 <= -z)
        have hre : (-z) * (-z) = z * z := by grind
        rw [hre] at hmul
        exact hmul
      · have hz0 : z = 0 := by omega
        subst hz0
        simp
  let Psum := pos z0 + pos z1 + pos z2 + pos z3 + pos z4 + pos z5 + pos z6
  let Nsum := neg z0 + neg z1 + neg z2 + neg z3 + neg z4 + neg z5 + neg z6
  let Pcnt := pind z0 + pind z1 + pind z2 + pind z3 + pind z4 + pind z5 + pind z6
  let Ncnt := nind z0 + nind z1 + nind z2 + nind z3 + nind z4 + nind z5 + nind z6
  have hPN_eq : Psum = Nsum := by
    have d0 := hdec z0; have d1 := hdec z1; have d2 := hdec z2
    have d3 := hdec z3; have d4 := hdec z4; have d5 := hdec z5; have d6 := hdec z6
    dsimp only [Psum, Nsum]
    omega
  have hP_le : Psum <= M * Pcnt := by
    have b0 := hpbd z0 h0; have b1 := hpbd z1 h1; have b2 := hpbd z2 h2
    have b3 := hpbd z3 h3; have b4 := hpbd z4 h4; have b5 := hpbd z5 h5; have b6 := hpbd z6 h6
    have hre : M * Pcnt = M * pind z0 + M * pind z1 + M * pind z2 + M * pind z3 +
                          M * pind z4 + M * pind z5 + M * pind z6 := by
      dsimp only [Pcnt]
      grind
    dsimp only [Psum]
    omega
  have hN_le : Nsum <= M * Ncnt := by
    have b0 := hnbd z0 h0; have b1 := hnbd z1 h1; have b2 := hnbd z2 h2
    have b3 := hnbd z3 h3; have b4 := hnbd z4 h4; have b5 := hnbd z5 h5; have b6 := hnbd z6 h6
    have hre : M * Ncnt = M * nind z0 + M * nind z1 + M * nind z2 + M * nind z3 +
                          M * nind z4 + M * nind z5 + M * nind z6 := by
      dsimp only [Ncnt]
      grind
    dsimp only [Nsum]
    omega
  have hcnt : Pcnt + Ncnt <= 7 := by
    have i0 := hind z0; have i1 := hind z1; have i2 := hind z2
    have i3 := hind z3; have i4 := hind z4; have i5 := hind z5; have i6 := hind z6
    dsimp only [Pcnt, Ncnt]
    omega
  have hPN_sum : Psum + Nsum <= 6 * M := by
    by_cases hp3 : Pcnt <= 3
    · have hm : M * Pcnt <= M * 3 := Int.mul_le_mul_of_nonneg_left hp3 hM
      omega
    · have hn3 : Ncnt <= 3 := by omega
      have hm : M * Ncnt <= M * 3 := Int.mul_le_mul_of_nonneg_left hn3 hM
      omega
  have hsq_sum : z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3 + z4 * z4 + z5 * z5 + z6 * z6 <=
                 M * (Psum + Nsum) := by
    have s0 := hsq z0 h0; have s1 := hsq z1 h1; have s2 := hsq z2 h2
    have s3 := hsq z3 h3; have s4 := hsq z4 h4; have s5 := hsq z5 h5; have s6 := hsq z6 h6
    have hre : M * (Psum + Nsum) =
        M * (pos z0 + neg z0) + M * (pos z1 + neg z1) + M * (pos z2 + neg z2) +
        M * (pos z3 + neg z3) + M * (pos z4 + neg z4) + M * (pos z5 + neg z5) +
        M * (pos z6 + neg z6) := by
      dsimp only [Psum, Nsum]
      grind
    omega
  have hfin : M * (Psum + Nsum) <= M * (6 * M) := Int.mul_le_mul_of_nonneg_left hPN_sum hM
  have hre6 : M * (6 * M) = 6 * (M * M) := by grind
  omega

/-- Supplementary sharpening of `f7_cubic_corr_implies_levelset_increment` from constant `49`
    to the exact sharp zero-sum constant `42`. -/
theorem f7_cubic_corr_implies_levelset_increment_sharp42 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    ∃ r, r < 7 ∧ Cyc7.N7 (cubicCorr7 n A P) <= 42 * (bucketDiscrep7 n A P r * bucketDiscrep7 n A P r) := by
  have hnorm := (f7_cubic_corr_implies_levelset_increment n A P).1
  let z0 := bucketDiscrep7 n A P 0
  let z1 := bucketDiscrep7 n A P 1
  let z2 := bucketDiscrep7 n A P 2
  let z3 := bucketDiscrep7 n A P 3
  let z4 := bucketDiscrep7 n A P 4
  let z5 := bucketDiscrep7 n A P 5
  let z6 := bucketDiscrep7 n A P 6
  have hsum0 : z0 + z1 + z2 + z3 + z4 + z5 + z6 = 0 := by
    dsimp only [z0, z1, z2, z3, z4, z5, z6]
    unfold bucketDiscrep7
    rw [← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add, ← intFinSum_add]
    let f : Nat → Int := fun x => (7 ^ n : Int) * indInt (A x) - card7 n A
    have hpt : ∀ x, x < 7 ^ n →
        (if P x % 7 = 0 then f x else 0) + (if P x % 7 = 1 then f x else 0) + (if P x % 7 = 2 then f x else 0) +
        (if P x % 7 = 3 then f x else 0) + (if P x % 7 = 4 then f x else 0) + (if P x % 7 = 5 then f x else 0) +
        (if P x % 7 = 6 then f x else 0) = f x := by
      intro x _
      have hm : P x % 7 = 0 ∨ P x % 7 = 1 ∨ P x % 7 = 2 ∨ P x % 7 = 3 ∨
                P x % 7 = 4 ∨ P x % 7 = 5 ∨ P x % 7 = 6 := by omega
      match hm with
      | Or.inl h => rw [h]; simp
      | Or.inr (Or.inl h) => rw [h]; simp
      | Or.inr (Or.inr (Or.inl h)) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => rw [h]; simp
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) => rw [h]; simp
    rw [intFinSum_congr (7 ^ n) hpt]
    dsimp only [f]
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
    have hM_cast : ((7 ^ n : Nat) : Int) = (7 ^ n : Int) := by
      rw [Int.natCast_pow]
      rfl
    rw [hM_cast]
    unfold card7
    grind
  let absI : Int → Int := fun z => if 0 <= z then z else -z
  have habs_nn : ∀ z : Int, 0 <= absI z := fun z => by dsimp only [absI]; split <;> omega
  have habs_sq : ∀ z : Int, absI z * absI z = z * z := fun z => by
    dsimp only [absI]
    split
    · rfl
    · grind
  have habs_le : ∀ z M : Int, absI z <= M → -M <= z ∧ z <= M := fun z M h => by
    dsimp only [absI] at h
    split at h <;> omega
  let v : Nat → Int := fun r => absI (bucketDiscrep7 n A P r)
  obtain ⟨r, hr, hmax⟩ := exists_max7 v
  have b0 := hmax 0 (by omega)
  have b1 := hmax 1 (by omega)
  have b2 := hmax 2 (by omega)
  have b3 := hmax 3 (by omega)
  have b4 := hmax 4 (by omega)
  have b5 := hmax 5 (by omega)
  have b6 := hmax 6 (by omega)
  dsimp only [v] at b0 b1 b2 b3 b4 b5 b6
  have h6 := zero_sum7_sq_le_6_max z0 z1 z2 z3 z4 z5 z6 (absI (bucketDiscrep7 n A P r)) hsum0
    (habs_nn (bucketDiscrep7 n A P r))
    (habs_le z0 _ b0) (habs_le z1 _ b1) (habs_le z2 _ b2) (habs_le z3 _ b3)
    (habs_le z4 _ b4) (habs_le z5 _ b5) (habs_le z6 _ b6)
  rw [habs_sq (bucketDiscrep7 n A P r)] at h6
  exact ⟨r, hr, by rw [hnorm]; dsimp only [z0, z1, z2, z3, z4, z5, z6] at h6; omega⟩

/-- Sharpness witness for constant `42` in `f7_cubic_corr_implies_levelset_increment_sharp42`:
    on `F_7^2` (`|F_7^2| = 49`), an explicit subset `A` of size 21 and coordinate phase
    `P(x) = x / 7` produce bucket discrepancies `(147, 147, 147, -147, -147, -147, 0)`,
    achieving `N7(cubicCorr7 2 A P) = 42 * 147^2 = 907578 > 0` with `Δ_r^2 <= 147^2` for all `r < 7`. -/
theorem f7_cubic_corr_constant_42_attained :
    ∃ (A : Nat → Bool) (P : Nat → Nat),
      0 < Cyc7.N7 (cubicCorr7 2 A P) ∧
      (∀ r, r < 7 → 42 * (bucketDiscrep7 2 A P r * bucketDiscrep7 2 A P r) <= Cyc7.N7 (cubicCorr7 2 A P)) ∧
      Cyc7.N7 (cubicCorr7 2 A P) = 42 * (bucketDiscrep7 2 A P 0 * bucketDiscrep7 2 A P 0) := by
  let A : Nat → Bool := fun x =>
    if x / 7 < 3 then decide (x % 7 < 6)
    else if x / 7 < 6 then false
    else decide (x % 7 < 3)
  let P : Nat → Nat := fun x => x / 7
  have hcard : card7 2 A = 21 := by decide
  have hbd : ∀ r, bucketDiscrep7 2 A P r =
      intFinSum (fun x => if P x % 7 = r then (49 : Int) * indInt (A x) - 21 else 0) 49 := fun r => by
    unfold bucketDiscrep7
    rw [hcard]
    rfl
  have hd0 : bucketDiscrep7 2 A P 0 = 147 := by rw [hbd 0]; decide
  have hd1 : bucketDiscrep7 2 A P 1 = 147 := by rw [hbd 1]; decide
  have hd2 : bucketDiscrep7 2 A P 2 = 147 := by rw [hbd 2]; decide
  have hd3 : bucketDiscrep7 2 A P 3 = -147 := by rw [hbd 3]; decide
  have hd4 : bucketDiscrep7 2 A P 4 = -147 := by rw [hbd 4]; decide
  have hd5 : bucketDiscrep7 2 A P 5 = -147 := by rw [hbd 5]; decide
  have hd6 : bucketDiscrep7 2 A P 6 = 0 := by rw [hbd 6]; decide
  have hN : Cyc7.N7 (cubicCorr7 2 A P) = 907578 := by
    have hnorm := (f7_cubic_corr_implies_levelset_increment 2 A P).1
    rw [hnorm, hd0, hd1, hd2, hd3, hd4, hd5, hd6]
    decide
  refine ⟨A, P, by omega, ?_, by rw [hN, hd0]; decide⟩
  intro r hr
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hN, hd0]; decide
  · rw [hN, hd1]; decide
  · rw [hN, hd2]; decide
  · rw [hN, hd3]; decide
  · rw [hN, hd4]; decide
  · rw [hN, hd5]; decide
  · rw [hN, hd6]; decide

end Erdos142.F7M04SingleRoundLoop
