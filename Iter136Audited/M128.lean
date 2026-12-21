set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M128 — Two-Function & Full 2D-Coset-Shifted Skew-Symmetry Annihilation on `F_5^n`

- **Original atlas filename:** `M03_2D_CosetShift_BilinearAnnihilationCore.lean`
- **Namespace:** `Erdos142.M03_2DCosetSkewAnnihilation`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to `intFinSum_swap` base-case unfolding, one-line `have ... := by ...; omega`
syntax parses, `Int.le_total 1 S` edge splitting in `int_cs_2d`, semicolon-separated fields in
`structure Cyc5`, `unfold f5Add` failing on nested occurrences, a Mathlib-only `push_cast` call
in `f5_char_orthog_trace`, rewrite ordering (`eb` before `eah`) in Step 1 of Main Theorem 1,
and slow `grind` saturation over 5-component `Cyc5` expressions inside large local contexts.
No mathematical defects were found in any of the 60 original theorem statements. All 60 original
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core,
together with 5 supplementary theorems (`cConj_mul`, `cMul_zeta1_eq_shift`, `gnorm_shift`,
`nonvacuity_m03_2d_coset_sharp_lagrangian_f5_2`, and `nonvacuity_m03_2d_coset_all_dim_sharp_const`)
refactoring the cyclotomic core for fast kernel checking and establishing both non-vacuity and
exact sharpness of all three main theorems (including a strictly skew-symmetric `F_5^2`
symplectic operator with `kerSkewCount = 1`, genuinely distinct functions `f1 ≠ f2`, nonzero 2D
coset shift `(h0, g0) = (5, 9)`, and Lagrangian vertical fiber `H0 = V^⊥` of size `5`, as well
as all-dimension exact attainment).

**Exact formal boundary:** This module formalizes in exact integer and `Z[ζ_5]` arithmetic:
(1) `F_5^n` additive/dot-product algebra and base-5 character orthogonality over `Cyc5`;
(2) the two-function affine-shifted bilinear skew-symmetry annihilation bound
`Phi^2 <= 16 * 5^n * kerSkewCount n M MT * (L2_f5 n f1)^2 * (L2_f5 n f2)^2` for every dimension
`n`, any two functions `f1, f2 : F_5^n → Int`, any additive linear map `M` with adjoint `MT`,
and every frequency shift `g0 < 5^n`;
(3) the full 2D-coset-shifted single-function annihilation bound
`Phi^2 <= 16 * 5^n * kerSkewCount n M MT * (L2_f5 n f)^4` for every 2D coset shift `(h0, g0)`
with zero constant loss via `f2(u) := f(u + h0)`; and
(4) the 2D-coset vertical-fiber subspace aggregation ceiling
`S^2 <= 16 * (card1D n H0)^2 * 5^n * kerSkewCount n M MT * (L2_f5 n f)^4` for any vertical
fiber indicator `H0 : Nat → Bool` and any 2D coset shift `(h0, g0)`.
This formalizes the two-function and 2D-coset-shifted skew-annihilation step of the Gowers
`U^3(F_5^n)` inverse framework; it does not formalize 2D subspace/fiber extraction
(Bogolyubov–Ruzsa / Freiman), full `U^3(F_5^n)` inverse bounds, or any density bound for
4-AP-free sets.
-/

namespace Erdos142.M03_2DCosetSkewAnnihilation

/-! ### Part 1: Finite Sums over `Int`, 2D CS, `F_5^n` Arithmetic & `Z[ζ_5]` Core -/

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

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k, Int.mul_add]

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k, Int.add_mul]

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

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) = intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem int_mul_sq_split (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [Int.mul_assoc x y (x * y), ← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y, ← Int.mul_assoc]

private theorem int_lin_comb_sq (t s a b : Int) :
    (t * a + s * b) * (t * a + s * b) =
    (t * t) * (a * a) + 2 * (t * s) * (a * b) + (s * s) * (b * b) := by
  have h1 : (t * a) * (t * a) = (t * t) * (a * a) := int_mul_sq_split t a
  have h2 : (s * b) * (s * b) = (s * s) * (b * b) := int_mul_sq_split s b
  have h3 : (t * a) * (s * b) = (t * s) * (a * b) := by
    rw [Int.mul_assoc t a (s * b), ← Int.mul_assoc a s b, Int.mul_comm a s, Int.mul_assoc s a b, ← Int.mul_assoc]
  have h4 : (s * b) * (t * a) = (t * s) * (a * b) := by
    rw [Int.mul_comm (s * b) (t * a), h3]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4, Int.mul_assoc 2]
  omega

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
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
        rw [intFinSum_congr k (fun j _ => int_lin_comb_sq t s (a i j) (b i j)),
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
            have hre : (-S) * (-S) = S * S := by
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by
          rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul,
              Int.mul_assoc 2, Int.mul_assoc (A + 1)]
          omega
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by
      have p1 : (B * B) * A = B * (A * B) := by
        rw [Int.mul_comm (B * B) A, ← Int.mul_assoc, Int.mul_comm A B, Int.mul_assoc, Int.mul_comm B A]
      have p2 : 2 * (B * (-S)) * S = -(2 * (B * (S * S))) := by
        rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_assoc 2, Int.mul_assoc B]
      have p3 : ((-S) * (-S)) * B = B * (S * S) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
      rw [p1, p2, p3, Int.mul_sub]
      omega
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hm := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    unfold f5Neg
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hm := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    omega

private theorem f5Sub_lt (n x y : Nat) : f5Sub n x y < 5 ^ n := f5Add_lt n x (f5Neg n y)

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by simp [f5Add] at hx ⊢; omega
  | n + 1, x, hx => by
    simp only [f5Add]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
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
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    omega

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Neg_add (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    f5Neg n (f5Add n a b) = f5Add n (f5Neg n a) (f5Neg n b) := by
  have _ := And.intro ha hb
  have h1 : f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b)) = 0 := by
    rw [f5Add_assoc, ← f5Add_assoc n b (f5Neg n a), f5Add_comm n b (f5Neg n a),
        f5Add_assoc n (f5Neg n a) b (f5Neg n b), f5Add_neg_self, f5Add_zero_right n _ (f5Neg_lt n a), f5Add_neg_self]
  have h2 : f5Add n (f5Neg n (f5Add n a b)) (f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b))) = f5Neg n (f5Add n a b) := by
    rw [h1, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n _) _, f5Add_neg_self, f5Add_comm, f5Add_zero_right n _ (f5Add_lt n _ _)] at h2
  exact h2.symm

theorem f5Neg_neg (n a : Nat) (ha : a < 5 ^ n) : f5Neg n (f5Neg n a) = a := by
  have h1 : f5Add n (f5Neg n (f5Neg n a)) (f5Add n (f5Neg n a) a) = f5Neg n (f5Neg n a) := by
    rw [f5Add_comm n (f5Neg n a) a, f5Add_neg_self, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n (f5Neg n a)), f5Add_neg_self, f5Add_comm, f5Add_zero_right n a ha] at h1
  exact h1.symm

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Dot
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    unfold f5Dot f5Add
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod,
        Nat.mod_mod (f5Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 5 * (x % 5) + _) % 5), Nat.mod_mod, Nat.mod_mod (g % 5 * (y % 5) + _), ← Nat.add_mod]
    congr 1
    rw [Nat.mul_add]
    omega

theorem f5Dot_add_left (n g1 g2 x : Nat) : f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_neg_swap : ∀ m a b, f5Dot m (f5Neg m a) b = f5Dot m a (f5Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    unfold f5Dot f5Neg
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, f5Dot_neg_swap q]
    have ha := Nat.mod_lt a (by omega : 0 < 5)
    have hb := Nat.mod_lt b (by omega : 0 < 5)
    have h2 : ((5 - a % 5) % 5 * (b % 5)) % 5 = ((a % 5) * ((5 - b % 5) % 5)) % 5 := by
      match a % 5, ha, b % 5, hb with
      | 0, _, _, _ | _, _, 0, _
      | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
      | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
      | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
      | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => simp
      | _ + 5, ha', _, _ => omega
      | _, _, _ + 5, hb' => omega
    rw [Nat.add_mod, h2, ← Nat.add_mod]

theorem f5Dot_neg_left (n g x : Nat) : (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self]
  have hz : ∀ m y, f5Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; unfold f5Dot; simp [ih]
  rw [hz]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        simp only [f5Add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ => simp [intFinSum]; omega
      | ⟨2, _⟩ => simp [intFinSum]; omega
      | ⟨3, _⟩ => simp [intFinSum]; omega
      | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

theorem intFinSum_f5_neg (f : Nat → Int) :
    ∀ n, intFinSum (fun x => f (f5Neg n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0 => by simp [intFinSum, f5Neg]
  | n + 1 => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 → intFinSum (fun q => f (f5Neg (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((5 - r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n → f5Neg (n + 1) (r + 5 * q) = (5 - r) % 5 + 5 * f5Neg n q := by
        intro q _
        simp only [f5Neg]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_neg (fun u => f ((5 - r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]
    simp [intFinSum]
    omega

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩
def cAdd (a b : Cyc5) : Cyc5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def cScale (k : Int) (a : Cyc5) : Cyc5 := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩
def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩
def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0*b.c0 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1,
   a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2,
   a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 + a.c3*b.c4 + a.c4*b.c3,
   a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 + a.c4*b.c4,
   a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0⟩
def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4
def gnorm (a : Cyc5) : Int := cTrace (cMul a (cConj a))
def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 1⟩
def cycFinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => cZero
  | k + 1 => cAdd (cycFinSum f k) (f k)

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by
  cases a; simp [cAdd, cZero]

theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by
  cases a; cases b; simp [cTrace, cAdd]; omega

theorem cTrace_zero : cTrace cZero = 0 := rfl

theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    simp only [cTrace, cScale, Int.mul_sub, ← Int.mul_assoc]
    rw [Int.mul_comm k 4]

theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  cases a; cases b; simp [cConj, cAdd]

theorem cConj_zero : cConj cZero = cZero := rfl

theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by
  cases a; simp [cConj, cScale]

theorem cConj_mul (a b : Cyc5) : cConj (cMul a b) = cMul (cConj a) (cConj b) := by
  cases a; cases b
  simp only [cConj, cMul, Cyc5.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  cases a; cases b; cases c
  simp only [cMul, cAdd, Cyc5.mk.injEq, Int.mul_add]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a; cases b; cases c
  simp only [cMul, cAdd, Cyc5.mk.injEq, Int.add_mul]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    cases b with
    | mk b0 b1 b2 b3 b4 =>
      simp only [cMul, Cyc5.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4]; omega

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a; cases b; cases c
  simp only [cMul, Cyc5.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a; cases b
  simp only [cMul, cScale, Int.mul_add, Int.mul_assoc]

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a; cases b
  simp only [cMul, cScale, Int.mul_add, Int.mul_left_comm]

def cShift (a : Cyc5) : Cyc5 := ⟨a.c4, a.c0, a.c1, a.c2, a.c3⟩

theorem cMul_zeta1_eq_shift (u : Cyc5) : cMul (zetaPow 1) u = cShift u := by
  cases u; simp [cMul, zetaPow, cShift]

theorem gnorm_shift (u : Cyc5) : gnorm (cShift u) = gnorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 =>
    have hmul : cMul (cShift ⟨a0, a1, a2, a3, a4⟩) (cConj (cShift ⟨a0, a1, a2, a3, a4⟩)) =
                cMul ⟨a0, a1, a2, a3, a4⟩ (cConj ⟨a0, a1, a2, a3, a4⟩) := by
      simp only [cShift, cConj, cMul, Cyc5.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    unfold gnorm
    rw [hmul]

theorem gnorm_mul_zeta (r : Nat) (u : Cyc5) : gnorm (cMul (zetaPow r) u) = gnorm u := by
  have hzmod : zetaPow r = zetaPow (r % 5) := by
    unfold zetaPow
    rw [Nat.mod_mod]
  rw [hzmod]
  have hr := Nat.mod_lt r (by omega : 0 < 5)
  cases u with
  | mk a0 a1 a2 a3 a4 =>
    match r % 5, hr with
    | 0, _ => simp [zetaPow, cMul]
    | 1, _ =>
      have h1 : cMul (zetaPow 1) ⟨a0, a1, a2, a3, a4⟩ = cShift ⟨a0, a1, a2, a3, a4⟩ := by
        simp [zetaPow, cMul, cShift]
      rw [h1, gnorm_shift]
    | 2, _ =>
      have h2 : cMul (zetaPow 2) ⟨a0, a1, a2, a3, a4⟩ = cShift (cShift ⟨a0, a1, a2, a3, a4⟩) := by
        simp [zetaPow, cMul, cShift]
      rw [h2, gnorm_shift, gnorm_shift]
    | 3, _ =>
      have h3 : cMul (zetaPow 3) ⟨a0, a1, a2, a3, a4⟩ = cShift (cShift (cShift ⟨a0, a1, a2, a3, a4⟩)) := by
        simp [zetaPow, cMul, cShift]
      rw [h3, gnorm_shift, gnorm_shift, gnorm_shift]
    | 4, _ =>
      have h4 : cMul (zetaPow 4) ⟨a0, a1, a2, a3, a4⟩ = cShift (cShift (cShift (cShift ⟨a0, a1, a2, a3, a4⟩))) := by
        simp [zetaPow, cMul, cShift]
      rw [h4, gnorm_shift, gnorm_shift, gnorm_shift, gnorm_shift]
    | _ + 5, hr' => omega

theorem cyc5_trace_sq_le_4_gnorm (u : Cyc5) : cTrace u * cTrace u <= 4 * gnorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 =>
    let d1 := a0 - a1
    let d2 := a0 - a2
    let d3 := a0 - a3
    let d4 := a0 - a4
    have hid : 4 * gnorm ⟨a0, a1, a2, a3, a4⟩ - cTrace ⟨a0, a1, a2, a3, a4⟩ * cTrace ⟨a0, a1, a2, a3, a4⟩ =
        5 * ((d1 - d2)*(d1 - d2) + (d1 - d3)*(d1 - d3) + (d1 - d4)*(d1 - d4) +
             (d2 - d3)*(d2 - d3) + (d2 - d4)*(d2 - d4) + (d3 - d4)*(d3 - d4)) := by
      have m4 : ∀ x y : Int, x * (4 * y) = 4 * (x * y) := fun x y => by
        rw [← Int.mul_assoc, Int.mul_comm x 4, Int.mul_assoc]
      simp only [d1, d2, d3, d4, gnorm, cTrace, cMul, cConj,
                 Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, m4]
      have c10 : a1 * a0 = a0 * a1 := Int.mul_comm a1 a0
      have c20 : a2 * a0 = a0 * a2 := Int.mul_comm a2 a0
      have c21 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
      have c30 : a3 * a0 = a0 * a3 := Int.mul_comm a3 a0
      have c31 : a3 * a1 = a1 * a3 := Int.mul_comm a3 a1
      have c32 : a3 * a2 = a2 * a3 := Int.mul_comm a3 a2
      have c40 : a4 * a0 = a0 * a4 := Int.mul_comm a4 a0
      have c41 : a4 * a1 = a1 * a4 := Int.mul_comm a4 a1
      have c42 : a4 * a2 = a2 * a4 := Int.mul_comm a4 a2
      have c43 : a4 * a3 = a3 * a4 := Int.mul_comm a4 a3
      rw [c10, c20, c21, c30, c31, c32, c40, c41, c42, c43]
      omega
    have h12 := int_sq_nonneg (d1 - d2)
    have h13 := int_sq_nonneg (d1 - d3)
    have h14 := int_sq_nonneg (d1 - d4)
    have h23 := int_sq_nonneg (d2 - d3)
    have h24 := int_sq_nonneg (d2 - d4)
    have h34 := int_sq_nonneg (d3 - d4)
    omega

theorem zero_abs_zeta_trace_amgm (x y : Int) (r : Nat) : x * y * cTrace (zetaPow r) <= 2 * (x * x + y * y) := by
  unfold zetaPow
  have hr := Nat.mod_lt r (by omega : 0 < 5)
  have h1 : 0 <= (x - y) * (x - y) := int_sq_nonneg (x - y)
  have h2 : 0 <= (x + y) * (x + y) := int_sq_nonneg (x + y)
  have h3 : 0 <= x * x := int_sq_nonneg x
  have h4 : 0 <= y * y := int_sq_nonneg y
  have he1 : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
    omega
  have he2 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  rw [he1] at h1
  rw [he2] at h2
  match r % 5, hr with
  | 0, _ => simp only [cTrace]; omega
  | 1, _ | 2, _ | 3, _ | 4, _ => simp only [cTrace]; omega
  | _ + 5, hr' => omega

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  have hb := Nat.mod_lt b (by omega : 0 < 5)
  rw [Nat.add_mod a b 5]
  match a % 5, ha, b % 5, hb with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl
  | _ + 5, ha', _, _ => omega
  | _, _, _ + 5, hb' => omega

theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  match a % 5, ha with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  | _ + 5, ha' => omega

theorem zetaPow_dot_neg (n g x : Nat) : cConj (zetaPow (f5Dot n g x)) = zetaPow (f5Dot n (f5Neg n g) x) := by
  rw [cConj_zetaPow]
  unfold zetaPow
  have h0 := f5Dot_neg_left n g x
  have hlt1 : f5Dot n (f5Neg n g) x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ q => unfold f5Dot; exact Nat.mod_lt _ (by omega)
  have hlt2 : f5Dot n g x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ q => unfold f5Dot; exact Nat.mod_lt _ (by omega)
  have heq : (5 - f5Dot n g x % 5) % 5 = f5Dot n (f5Neg n g) x % 5 := by
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    omega
  rw [heq]

theorem cycFinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycFinSum]
    rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cycFinSum_add (f g : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_add f g k]
    cases cycFinSum f k
    cases cycFinSum g k
    cases f k
    cases g k
    simp only [cAdd, Cyc5.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem cycFinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul c (f i)) k = cMul c (cycFinSum f k)
  | 0 => by simp [cycFinSum, cMul_zero_right]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_left c f k, cMul_add_left]

theorem cycFinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul (f i) c) k = cMul (cycFinSum f k) c
  | 0 => by simp [cycFinSum, cMul_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_right c f k, cMul_add_right]

theorem cycFinSum_conj (f : Nat → Cyc5) :
    ∀ k, cConj (cycFinSum f k) = cycFinSum (fun i => cConj (f i)) k
  | 0 => by simp [cycFinSum, cConj_zero]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cConj_add, cycFinSum_conj f k]

theorem cycFinSum_trace (f : Nat → Cyc5) :
    ∀ k, cTrace (cycFinSum f k) = intFinSum (fun i => cTrace (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, cTrace_zero]
  | k + 1 => by
    simp only [cycFinSum, intFinSum]
    rw [cTrace_add, cycFinSum_trace f k]

theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd, cZero]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) = cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero => cases cycFinSum f (5 * m); simp [cycFinSum, cAdd, cZero]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [cycFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        cases cycFinSum f (5 * m)
        cases cycFinSum (fun r => f (r + 5 * m)) r
        cases f (5 * m + r)
        simp only [cAdd, Cyc5.mk.injEq]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n → cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
           if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by
    simp at ha
    subst ha
    simp [cycFinSum, f5Dot, zetaPow, cAdd_zero_left]
    cases u
    simp [cMul, cTrace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split]
    have hfact : ∀ r, r < 5 → cycFinSum (fun q => zetaPow (f5Dot (n + 1) a (r + 5 * q))) (5 ^ n) =
        cMul (zetaPow ((a % 5) * r)) (cycFinSum (fun q => zetaPow (f5Dot n (a / 5) q)) (5 ^ n)) := by
      intro r hr
      rw [← cycFinSum_mul_left]
      apply cycFinSum_congr (5 ^ n)
      intro q _
      simp only [f5Dot]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
    rw [ih]
    have h1d : ∀ d : Fin 5, cTrace (cMul u (cycFinSum (fun r => zetaPow (d.val * r)) 5)) =
        if d.val = 0 then 5 * cTrace u else 0 := by
      intro d
      match d with
      | ⟨0, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨1, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨2, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨3, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨4, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
    have h1d' := h1d ⟨a % 5, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 5
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢
      rw [h1d', Int.natCast_mul]
      change ((5 ^ n : Nat) : Int) * ((5 : Int) * cTrace u) = (5 : Int) * ((5 ^ n : Nat) : Int) * cTrace u
      rw [← Int.mul_assoc, Int.mul_comm ((5 ^ n : Nat) : Int) (5 : Int)]
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-! ### Part 2: THEOREMS 1, 2 & 3 — TWO-FUNCTION & FULL 2D-COSET-SHIFTED SKEW ANNIHILATION! -/

def dft5 (n : Nat) (F : Nat → Int) (g : Nat) : Cyc5 :=
  cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)

def W_two (n : Nat) (f1 f2 : Nat → Int) (h g : Nat) : Int :=
  gnorm (dft5 n (fun x => f1 x * f2 (f5Add n x h)) g)

def W_spec (n : Nat) (f : Nat → Int) (h g : Nat) : Int := W_two n f f h g

def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)

def kerSkewCount (n : Nat) (M MT : Nat → Nat) : Int :=
  intFinSum (fun k => if f5Sub n (M k) (MT k) = 0 then 1 else 0) (5 ^ n)

def card1D (n : Nat) (S : Nat → Bool) : Int :=
  intFinSum (fun x => if S x then 1 else 0) (5 ^ n)

private theorem int_reassoc_4 (p q r s t : Int) :
    (p * q) * ((r * s) * t) = (p * s) * (r * q) * t := by
  rw [← Int.mul_assoc (p * q) (r * s) t]
  congr 1
  rw [Int.mul_assoc p q (r * s), ← Int.mul_assoc q r s, Int.mul_comm q r,
      Int.mul_assoc r q s, Int.mul_comm q s, ← Int.mul_assoc r s q,
      Int.mul_comm r s, Int.mul_assoc s r q, ← Int.mul_assoc p s (r * q)]

/-- **MAIN THEOREM 1 (TWO-FUNCTION EXACT CONSTANT-1 AFFINE SKEW-SYMMETRY ANNIHILATION)**:
    For EVERY `n : Nat`, ANY TWO functions `f1, f2 : F_5^n → Int`, ANY additive linear map `M` with adjoint `MT`,
    and EVERY frequency shift `g0 < 5^n`:
      **`(∑_{h < 5^n} W_two n f1 f2 h (f5Add n (M h) g0))^2 <= 16 * 5^n * kerSkewCount n M MT * (L2(f1)^2 * L2(f2)^2)`**! -/
theorem m03_two_func_affine_skew_annihilation_cyc5 (n : Nat) (f1 f2 : Nat → Int) (M MT : Nat → Nat)
    (g0 : Nat) (hg0 : g0 < 5 ^ n)
    (hM_lt : ∀ x, x < 5 ^ n → M x < 5 ^ n)
    (hMT_lt : ∀ x, x < 5 ^ n → MT x < 5 ^ n)
    (hM_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y))
    (hadj : ∀ h b, h < 5 ^ n → b < 5 ^ n → f5Dot n (M h) b = f5Dot n h (MT b)) :
    let Phi := intFinSum (fun h => W_two n f1 f2 h (f5Add n (M h) g0)) (5 ^ n)
    let L1 := L2_f5 n f1
    let L2 := L2_f5 n f2
    Phi * Phi <= 16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L1 * L1) * (L2 * L2)) := by
  intro Phi L1 L2
  have _ := hg0
  have hM_neg : ∀ x, x < 5 ^ n → M (f5Neg n x) = f5Neg n (M x) := by
    intro x hx
    have h0 : M 0 = 0 := by
      have h1 := hM_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      rw [f5Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
      have h2 := congrArg (fun u => f5Sub n u (M 0)) h1
      rw [f5Add_sub_cancel n (M 0) (M 0) (hM_lt 0 (Nat.pow_pos (by omega)))] at h2
      unfold f5Sub at h2
      rw [f5Add_neg_self] at h2
      exact h2.symm
    have h1 := hM_add x (f5Neg n x) hx (f5Neg_lt n x)
    rw [f5Add_neg_self, h0] at h1
    have h2 : f5Add n (f5Neg n (M x)) (f5Add n (M x) (M (f5Neg n x))) = f5Neg n (M x) := by
      rw [← h1, f5Add_zero_right n _ (f5Neg_lt n _)]
    rw [← f5Add_assoc, f5Add_comm n (f5Neg n (M x)), f5Add_neg_self, f5Add_comm,
        f5Add_zero_right n _ (hM_lt _ (f5Neg_lt n x))] at h2
    exact h2
  have hMT_neg : ∀ x, x < 5 ^ n → MT (f5Neg n x) = f5Neg n (MT x) := by
    intro x hx
    have h0 : MT 0 = 0 := by
      have h1 := hMT_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      rw [f5Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
      have h2 := congrArg (fun u => f5Sub n u (MT 0)) h1
      rw [f5Add_sub_cancel n (MT 0) (MT 0) (hMT_lt 0 (Nat.pow_pos (by omega)))] at h2
      unfold f5Sub at h2
      rw [f5Add_neg_self] at h2
      exact h2.symm
    have h1 := hMT_add x (f5Neg n x) hx (f5Neg_lt n x)
    rw [f5Add_neg_self, h0] at h1
    have h2 : f5Add n (f5Neg n (MT x)) (f5Add n (MT x) (MT (f5Neg n x))) = f5Neg n (MT x) := by
      rw [← h1, f5Add_zero_right n _ (f5Neg_lt n _)]
    rw [← f5Add_assoc, f5Add_comm n (f5Neg n (MT x)), f5Add_neg_self, f5Add_comm,
        f5Add_zero_right n _ (hMT_lt _ (f5Neg_lt n x))] at h2
    exact h2
  let U : Nat → Nat → Cyc5 := fun a b =>
    cycFinSum (fun d => cScale (f1 d * f2 (f5Sub n (f5Add n a b) d))
      (zetaPow ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M b) (MT a))) d))) (5 ^ n)
  let Z : Nat → Nat → Cyc5 := fun a b => cMul (zetaPow (f5Dot n (M b) a + f5Dot n g0 a)) (U a b)
  -- STEP 1: Exact re-indexing `Phi = ∑_{a, b} (f1 a * f2 b) * cTrace (Z a b)`
  have hPhi_eq : Phi = intFinSum (fun a => intFinSum (fun b => (f1 a * f2 b) * cTrace (Z a b)) (5 ^ n)) (5 ^ n) := by
    unfold Phi W_two gnorm dft5
    have h1 : ∀ h, h < 5 ^ n →
        cTrace (cMul (cycFinSum (fun x => cScale (f1 x * f2 (f5Add n x h)) (zetaPow (f5Dot n (f5Add n (M h) g0) x))) (5 ^ n))
                     (cConj (cycFinSum (fun x => cScale (f1 x * f2 (f5Add n x h)) (zetaPow (f5Dot n (f5Add n (M h) g0) x))) (5 ^ n)))) =
        intFinSum (fun a => intFinSum (fun d =>
          (f1 a * f2 (f5Add n d h)) * (f1 d * f2 (f5Add n a h)) * cTrace (zetaPow (f5Dot n (f5Add n (M h) g0) (f5Sub n a d)))) (5 ^ n)) (5 ^ n) := by
      intro h _
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro a _
      rw [← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro d _
      rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
      have hz : cMul (zetaPow (f5Dot n (f5Add n (M h) g0) a)) (cConj (zetaPow (f5Dot n (f5Add n (M h) g0) d))) =
                zetaPow (f5Dot n (f5Add n (M h) g0) (f5Sub n a d)) := by
        rw [zetaPow_dot_neg, zetaPow_mul]
        unfold zetaPow
        rw [f5Dot_neg_swap, ← f5Dot_add_right]
        unfold f5Sub
        have hlt : f5Dot n (f5Add n (M h) g0) (f5Add n a (f5Neg n d)) < 5 := by
          cases n with
          | zero => simp [f5Dot]
          | succ q => unfold f5Dot; exact Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hlt]
      rw [hz]
      exact int_reassoc_4 (f1 a) (f2 (f5Add n a h)) (f1 d) (f2 (f5Add n d h)) _
    rw [intFinSum_congr (5 ^ n) h1, intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro a ha
    rw [intFinSum_swap]
    have hd_tr : ∀ d, d < 5 ^ n →
        intFinSum (fun h => (f1 a * f2 (f5Add n d h)) * (f1 d * f2 (f5Add n a h)) * cTrace (zetaPow (f5Dot n (f5Add n (M h) g0) (f5Sub n a d)))) (5 ^ n) =
        intFinSum (fun b => (f1 a * f2 b) * (f1 d * f2 (f5Sub n (f5Add n a b) d)) *
          cTrace (cMul (zetaPow (f5Dot n (M b) a + f5Dot n g0 a))
                       (zetaPow ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M b) (MT a))) d)))) (5 ^ n) := by
      intro d hd
      rw [← intFinSum_f5_translate (fun b => (f1 a * f2 b) * (f1 d * f2 (f5Sub n (f5Add n a b) d)) *
        cTrace (cMul (zetaPow (f5Dot n (M b) a + f5Dot n g0 a))
                     (zetaPow ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M b) (MT a))) d)))) n d]
      apply intFinSum_congr (5 ^ n)
      intro h hh
      have eb : f5Add n h d = f5Add n d h := f5Add_comm n h d
      have eah : f5Sub n (f5Add n a (f5Add n h d)) d = f5Add n a h := by
        unfold f5Sub
        rw [← f5Add_assoc n a h d, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n _ (f5Add_lt n a h)]
      rw [eah, eb]
      congr 1
      congr 1
      rw [zetaPow_mul]
      unfold zetaPow
      have hphase : f5Dot n (f5Add n (M h) g0) (f5Sub n a d) % 5 =
          ((f5Dot n (M (f5Add n d h)) a + f5Dot n g0 a) +
           ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M (f5Add n d h)) (MT a))) d)) % 5 := by
        have hlt_dot : f5Dot n (f5Add n (M h) g0) (f5Sub n a d) < 5 := by
          cases n with
          | zero => simp [f5Dot]
          | succ q => unfold f5Dot; exact Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hlt_dot, f5Dot_add_left, hM_add d h hd hh]
        have hL1 : f5Dot n (M h) (f5Sub n a d) = (f5Dot n (M h) a + f5Dot n (f5Neg n (M h)) d) % 5 := by
          unfold f5Sub
          rw [f5Dot_add_right, f5Dot_neg_swap]
        have hL2 : f5Dot n g0 (f5Sub n a d) = (f5Dot n g0 a + f5Dot n (f5Neg n g0) d) % 5 := by
          unfold f5Sub
          rw [f5Dot_add_right, f5Dot_neg_swap]
        have hR1 : f5Dot n (f5Add n (M d) (M h)) a = (f5Dot n (M d) a + f5Dot n (M h) a) % 5 :=
          f5Dot_add_left n _ _ a
        have hR2 : f5Dot n (f5Neg n (f5Add n (f5Add n (M d) (M h)) (MT a))) d =
                   (f5Dot n (f5Neg n (M d)) d + f5Dot n (f5Neg n (M h)) d + f5Dot n (f5Neg n (MT a)) d) % 5 := by
          rw [f5Neg_add n _ _ (f5Add_lt n _ _) (hMT_lt a ha), f5Neg_add n _ _ (hM_lt d hd) (hM_lt h hh),
              f5Dot_add_left, f5Dot_add_left, Nat.add_mod (_ % 5), Nat.mod_mod, ← Nat.add_mod]
        have hcancel1 : (f5Dot n (M d) d + f5Dot n (f5Neg n (M d)) d) % 5 = 0 := by
          rw [Nat.add_comm]
          exact f5Dot_neg_left n (M d) d
        have hcancel2 : (f5Dot n (M d) a + f5Dot n (f5Neg n (MT a)) d) % 5 = 0 := by
          rw [hadj d a hd ha, f5Dot_comm n d (MT a), Nat.add_comm]
          exact f5Dot_neg_left n (MT a) d
        rw [hL1, hL2, hR1, hR2]
        omega
      rw [hphase]
    rw [intFinSum_congr (5 ^ n) hd_tr, intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro b _
    rw [intFinSum_congr (5 ^ n) (fun d _ => by
          rw [cMul_scale_right, cTrace_scale, Int.mul_assoc] : ∀ d, d < 5 ^ n →
      (f1 a * f2 b) * (f1 d * f2 (f5Sub n (f5Add n a b) d)) *
        cTrace (cMul (zetaPow (f5Dot n (M b) a + f5Dot n g0 a))
                     (zetaPow ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M b) (MT a))) d))) =
      (f1 a * f2 b) * cTrace (cMul (zetaPow (f5Dot n (M b) a + f5Dot n g0 a))
        (cScale (f1 d * f2 (f5Sub n (f5Add n a b) d))
          (zetaPow ((f5Dot n (M d) d + f5Dot n (f5Neg n g0) d) + f5Dot n (f5Neg n (f5Add n (M b) (MT a))) d))))),
      intFinSum_mul_left]
    congr 1
    unfold Z U
    rw [← cycFinSum_mul_left, cycFinSum_trace]
  -- STEP 2: Apply 2D CS in `(a, b)` + `cTrace^2 <= 4 * gnorm` + `gnorm (ζ * U) = gnorm U`
  have hStep1 : Phi * Phi <= 4 * (L1 * L2) * intFinSum (fun a => intFinSum (fun b => gnorm (U a b)) (5 ^ n)) (5 ^ n) := by
    rw [hPhi_eq]
    have hcs := int_cs_2d (fun a b => f1 a * f2 b) (fun a b => cTrace (Z a b)) (5 ^ n) (5 ^ n)
    have hff : intFinSum (fun a => intFinSum (fun b => (f1 a * f2 b) * (f1 a * f2 b)) (5 ^ n)) (5 ^ n) = L1 * L2 := by
      unfold L1 L2 L2_f5
      rw [intFinSum_congr (5 ^ n) (fun a _ => by
            rw [intFinSum_congr (5 ^ n) (fun b _ => int_mul_sq_split (f1 a) (f2 b)), intFinSum_mul_left]),
          intFinSum_mul_right]
    rw [hff] at hcs
    have htr4 : intFinSum (fun a => intFinSum (fun b => cTrace (Z a b) * cTrace (Z a b)) (5 ^ n)) (5 ^ n) <=
                4 * intFinSum (fun a => intFinSum (fun b => gnorm (U a b)) (5 ^ n)) (5 ^ n) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ n)
      intro a _
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ n)
      intro b _
      have h1 := cyc5_trace_sq_le_4_gnorm (Z a b)
      unfold Z at h1
      rw [gnorm_mul_zeta] at h1
      exact h1
    have hL1L2_nn : 0 <= L1 * L2 :=
      Int.mul_nonneg (intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
                     (intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
    have hm := Int.mul_le_mul_of_nonneg_left htr4 hL1L2_nn
    have hre : (L1 * L2) * (4 * intFinSum (fun a => intFinSum (fun b => gnorm (U a b)) (5 ^ n)) (5 ^ n)) =
               4 * (L1 * L2) * intFinSum (fun a => intFinSum (fun b => gnorm (U a b)) (5 ^ n)) (5 ^ n) := by
      rw [← Int.mul_assoc, Int.mul_comm (L1 * L2) 4]
    rw [hre] at hm
    exact Int.le_trans hcs hm
  -- STEP 3: Change variables `s = a + b` (`a = s - b`), sum over `b` to kill `(M - MT)(d1 - d2) ≠ 0`, bound by `4 * 5^n * kerSkew * (L1 * L2)`
  have hStep2 : intFinSum (fun a => intFinSum (fun b => gnorm (U a b)) (5 ^ n)) (5 ^ n) <=
                4 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * (L1 * L2) := by
    rw [intFinSum_swap]
    let qd : Nat → Nat := fun d => f5Dot n (M d) d + f5Dot n (f5Neg n g0) d
    have hb_tr : ∀ b, b < 5 ^ n →
        intFinSum (fun a => gnorm (U a b)) (5 ^ n) =
        intFinSum (fun s => intFinSum (fun d1 => intFinSum (fun d2 =>
          (f1 d1 * f2 (f5Sub n s d1)) * (f1 d2 * f2 (f5Sub n s d2)) *
          cTrace (cMul (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (MT s)) d1))
                             (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (MT s)) d2))))
                       (zetaPow (f5Dot n (f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2))) b)))) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro b hb
      rw [← intFinSum_f5_translate (fun a => gnorm (U a b)) n (f5Neg n b)]
      apply intFinSum_congr (5 ^ n)
      intro s hs
      have hab : f5Add n (f5Add n s (f5Neg n b)) b = s := f5Sub_add_cancel n s b hs
      unfold gnorm U
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro d1 hd1
      rw [← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n)
      intro d2 hd2
      rw [hab, cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
      have hz : cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (f5Add n (M b) (MT (f5Add n s (f5Neg n b))))) d1))
                     (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (f5Add n (M b) (MT (f5Add n s (f5Neg n b))))) d2))) =
                cMul (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (MT s)) d1))
                           (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (MT s)) d2))))
                     (zetaPow (f5Dot n (f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2))) b)) := by
        have hcz_mul : ∀ p q, cConj (zetaPow (p + q)) = cMul (cConj (zetaPow p)) (cConj (zetaPow q)) := fun p q => by
          rw [← zetaPow_mul, cConj_mul]
        have hlin : f5Add n (M b) (MT (f5Add n s (f5Neg n b))) = f5Add n (MT s) (f5Sub n (M b) (MT b)) := by
          rw [hMT_add s (f5Neg n b) hs (f5Neg_lt n b), hMT_neg b hb]
          unfold f5Sub
          rw [← f5Add_assoc, f5Add_comm n (M b) (MT s), f5Add_assoc]
        rw [hlin, f5Neg_add n _ _ (hMT_lt s hs) (f5Sub_lt n _ _)]
        rw [f5Dot_add_left n _ _ d1, f5Dot_add_left n _ _ d2]
        have hz_mod : ∀ p q, zetaPow (p + q % 5) = cMul (zetaPow p) (zetaPow q) := fun p q => by
          rw [zetaPow_mul]
          unfold zetaPow
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hz_mod _ (f5Dot n (f5Neg n (MT s)) d1 + _), hz_mod _ (f5Dot n (f5Neg n (MT s)) d2 + _)]
        rw [← zetaPow_mul (f5Dot n (f5Neg n (MT s)) d1), ← zetaPow_mul (f5Dot n (f5Neg n (MT s)) d2)]
        rw [cConj_mul, cConj_mul, ← zetaPow_mul (qd d1), hcz_mul (qd d2),
            ← cMul_assoc (zetaPow (qd d1)), ← cMul_assoc (cConj (zetaPow (qd d2)))]
        have h4 : ∀ p q r t : Cyc5, cMul (cMul p q) (cMul r t) = cMul (cMul p r) (cMul q t) := fun p q r t => by
          rw [cMul_assoc, ← cMul_assoc q r t, cMul_comm q r, cMul_assoc r q t, ← cMul_assoc]
        rw [h4]
        congr 1
        rw [zetaPow_dot_neg, zetaPow_mul]
        unfold zetaPow
        have h1' : (f5Dot n (f5Neg n (f5Sub n (M b) (MT b))) d1 + f5Dot n (f5Neg n (f5Neg n (f5Sub n (M b) (MT b)))) d2) % 5 =
                   f5Dot n (f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2))) b % 5 := by
          rw [f5Neg_neg n _ (f5Sub_lt n _ _)]
          have hskew_adj : ∀ x, x < 5 ^ n → f5Dot n (f5Sub n (M b) (MT b)) x = f5Dot n (f5Neg n (f5Sub n (M x) (MT x))) b := by
            intro x hx
            unfold f5Sub
            rw [f5Neg_add n _ _ (hM_lt x hx) (f5Neg_lt n (MT x)), f5Neg_neg n _ (hMT_lt x hx),
                f5Dot_add_left, f5Dot_add_left, f5Dot_neg_swap, f5Dot_neg_swap]
            rw [hadj b x hb hx, f5Dot_comm n b (MT x), f5Dot_comm n (MT b) (f5Neg n x), ← f5Dot_neg_swap,
                ← hadj (f5Neg n x) b (f5Neg_lt n x) hb, hM_neg x hx, f5Dot_neg_swap, Nat.add_comm]
          rw [f5Dot_neg_swap, hskew_adj (f5Neg n d1) (f5Neg_lt n d1), hskew_adj d2 hd2]
          rw [hM_neg d1 hd1, hMT_neg d1 hd1]
          have hsub_neg : f5Sub n (f5Neg n (M d1)) (f5Neg n (MT d1)) = f5Neg n (f5Sub n (M d1) (MT d1)) := by
            unfold f5Sub
            rw [f5Neg_add n _ _ (hM_lt d1 hd1) (f5Neg_lt n (MT d1))]
          rw [hsub_neg, f5Neg_neg n _ (f5Sub_lt n _ _), ← f5Dot_add_left]
          have hlin2 : f5Add n (f5Sub n (M d1) (MT d1)) (f5Neg n (f5Sub n (M d2) (MT d2))) =
                       f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) := by
            unfold f5Sub
            rw [hM_add d1 (f5Neg n d2) hd1 (f5Neg_lt n d2), hMT_add d1 (f5Neg n d2) hd1 (f5Neg_lt n d2),
                hM_neg d2 hd2, hMT_neg d2 hd2,
                f5Neg_add n _ _ (hM_lt d2 hd2) (f5Neg_lt n (MT d2)), f5Neg_add n _ _ (hMT_lt d1 hd1) (f5Neg_lt n (MT d2))]
            rw [f5Add_assoc, ← f5Add_assoc n (f5Neg n (MT d1)) (f5Neg n (M d2)),
                f5Add_comm n (f5Neg n (MT d1)) (f5Neg n (M d2)),
                f5Add_assoc n (f5Neg n (M d2)) (f5Neg n (MT d1)), ← f5Add_assoc]
          have hlt_dot2 : f5Dot n (f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2))) b < 5 := by
            cases n with
            | zero => simp [f5Dot]
            | succ q => unfold f5Dot; exact Nat.mod_lt _ (by omega)
          rw [hlin2, Nat.mod_eq_of_lt hlt_dot2]
        rw [h1']
      change (f1 d1 * f2 (f5Sub n s d1)) * ((f1 d2 * f2 (f5Sub n s d2)) *
             cTrace (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (f5Add n (M b) (MT (f5Add n s (f5Neg n b))))) d1))
                          (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (f5Add n (M b) (MT (f5Add n s (f5Neg n b))))) d2))))) = _
      rw [hz, ← Int.mul_assoc]
    rw [intFinSum_congr (5 ^ n) hb_tr, intFinSum_swap]
    have hs_swap : ∀ s, s < 5 ^ n →
        intFinSum (fun b => intFinSum (fun d1 => intFinSum (fun d2 =>
          (f1 d1 * f2 (f5Sub n s d1)) * (f1 d2 * f2 (f5Sub n s d2)) *
          cTrace (cMul (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (MT s)) d1))
                             (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (MT s)) d2))))
                       (zetaPow (f5Dot n (f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2))) b)))) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        ((5 ^ n : Nat) : Int) * intFinSum (fun d1 => intFinSum (fun d2 =>
          if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
            (f1 d1 * f2 (f5Sub n s d1)) * (f1 d2 * f2 (f5Sub n s d2)) *
            cTrace (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (MT s)) d1))
                         (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (MT s)) d2))))
          else 0) (5 ^ n)) (5 ^ n) := by
      intro s _
      rw [intFinSum_swap, ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d1 _
      rw [intFinSum_swap, ← intFinSum_mul_left]
      apply intFinSum_congr (5 ^ n)
      intro d2 _
      rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left, f5_char_orthog_trace _ n _ (f5Sub_lt n _ _)]
      by_cases h0 : f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0
      · simp only [h0, ite_true]
        rw [← Int.mul_assoc, Int.mul_comm _ ((5 ^ n : Nat) : Int), Int.mul_assoc]
      · simp [h0]
    rw [intFinSum_congr (5 ^ n) hs_swap, intFinSum_mul_left]
    have hpt_le : ∀ s d1 d2, s < 5 ^ n → d1 < 5 ^ n → d2 < 5 ^ n →
        (if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
          (f1 d1 * f2 (f5Sub n s d1)) * (f1 d2 * f2 (f5Sub n s d2)) *
          cTrace (cMul (zetaPow (qd d1 + f5Dot n (f5Neg n (MT s)) d1))
                       (cConj (zetaPow (qd d2 + f5Dot n (f5Neg n (MT s)) d2))))
         else 0) <=
        (if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
          2 * ((f1 d1 * f2 (f5Sub n s d1)) * (f1 d1 * f2 (f5Sub n s d1)) +
               (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))
         else 0) := by
      intro s d1 d2 _ _ _
      by_cases h0 : f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0
      · simp only [h0, ite_true]
        rw [cConj_zetaPow, zetaPow_mul]
        exact zero_abs_zeta_trace_amgm _ _ _
      · simp [h0]
    have hmono := intFinSum_mono (5 ^ n) (fun s hs => intFinSum_mono (5 ^ n) (fun d1 hd1 => intFinSum_mono (5 ^ n) (fun d2 hd2 => hpt_le s d1 d2 hs hd1 hd2)))
    have heval : intFinSum (fun s => intFinSum (fun d1 => intFinSum (fun d2 =>
          if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
            2 * ((f1 d1 * f2 (f5Sub n s d1)) * (f1 d1 * f2 (f5Sub n s d1)) +
                 (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))
          else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        4 * kerSkewCount n M MT * (L1 * L2) := by
      have hsw_d : ∀ s, intFinSum (fun d1 => intFinSum (fun d2 =>
            if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
              2 * ((f1 d1 * f2 (f5Sub n s d1)) * (f1 d1 * f2 (f5Sub n s d1)) +
                   (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))
            else 0) (5 ^ n)) (5 ^ n) =
          intFinSum (fun k => (if f5Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
            intFinSum (fun d2 => 2 * ((f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) * (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) +
                                      (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))) (5 ^ n)) (5 ^ n) := by
        intro s
        rw [intFinSum_swap]
        have htr : ∀ d2, d2 < 5 ^ n →
            intFinSum (fun d1 => if f5Sub n (M (f5Sub n d1 d2)) (MT (f5Sub n d1 d2)) = 0 then
              2 * ((f1 d1 * f2 (f5Sub n s d1)) * (f1 d1 * f2 (f5Sub n s d1)) + (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2))) else 0) (5 ^ n) =
            intFinSum (fun k => (if f5Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
              (2 * ((f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) * (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) +
                    (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2))))) (5 ^ n) := by
          intro d2 _
          rw [← intFinSum_f5_translate _ n d2]
          apply intFinSum_congr (5 ^ n)
          intro k hk
          rw [f5Add_sub_cancel n k d2 hk]
          by_cases h0 : f5Sub n (M k) (MT k) = 0 <;> simp [h0]
        rw [intFinSum_congr (5 ^ n) htr, intFinSum_swap]
        apply intFinSum_congr (5 ^ n)
        intro k _
        rw [intFinSum_mul_left]
      rw [intFinSum_congr (5 ^ n) (fun s _ => hsw_d s), intFinSum_swap]
      have hk_eval : ∀ k, k < 5 ^ n →
          intFinSum (fun s => (if f5Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
            intFinSum (fun d2 => 2 * ((f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) * (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) +
                                      (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))) (5 ^ n)) (5 ^ n) =
          (if f5Sub n (M k) (MT k) = 0 then (1 : Int) else 0) * (4 * (L1 * L2)) := by
        intro k _
        rw [intFinSum_mul_left]
        congr 1
        have hd2_eval : ∀ d2, d2 < 5 ^ n →
            intFinSum (fun s => 2 * ((f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) * (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) +
                                     (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2)))) (5 ^ n) =
            2 * ((f1 (f5Add n k d2) * f1 (f5Add n k d2)) * L2 + (f1 d2 * f1 d2) * L2) := by
          intro d2 _
          rw [intFinSum_mul_left, intFinSum_add]
          have hs1 : intFinSum (fun s => (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2))) * (f1 (f5Add n k d2) * f2 (f5Sub n s (f5Add n k d2)))) (5 ^ n) =
                     (f1 (f5Add n k d2) * f1 (f5Add n k d2)) * L2 := by
            unfold L2 L2_f5
            rw [intFinSum_congr (5 ^ n) (fun s _ => int_mul_sq_split (f1 (f5Add n k d2)) (f2 (f5Sub n s (f5Add n k d2)))),
                intFinSum_mul_left]
            congr 1
            unfold f5Sub
            exact intFinSum_f5_translate (fun u => f2 u * f2 u) n _
          have hs2 : intFinSum (fun s => (f1 d2 * f2 (f5Sub n s d2)) * (f1 d2 * f2 (f5Sub n s d2))) (5 ^ n) = (f1 d2 * f1 d2) * L2 := by
            unfold L2 L2_f5
            rw [intFinSum_congr (5 ^ n) (fun s _ => int_mul_sq_split (f1 d2) (f2 (f5Sub n s d2))),
                intFinSum_mul_left]
            congr 1
            unfold f5Sub
            exact intFinSum_f5_translate (fun u => f2 u * f2 u) n _
          rw [hs1, hs2]
        rw [intFinSum_swap, intFinSum_congr (5 ^ n) hd2_eval]
        rw [intFinSum_mul_left, intFinSum_add, intFinSum_mul_right, intFinSum_mul_right]
        have ht1 : intFinSum (fun d2 => f1 (f5Add n k d2) * f1 (f5Add n k d2)) (5 ^ n) = L1 := by
          rw [intFinSum_congr (5 ^ n) (fun d2 _ => by rw [f5Add_comm n k d2])]
          exact intFinSum_f5_translate (fun u => f1 u * f1 u) n k
        rw [ht1]
        change 2 * (L1 * L2 + L1 * L2) = 4 * (L1 * L2)
        omega
      rw [intFinSum_congr (5 ^ n) hk_eval, intFinSum_mul_right]
      unfold kerSkewCount
      rw [← Int.mul_assoc, Int.mul_comm _ 4]
    rw [heval] at hmono
    have hN_nn : (0 : Int) <= ((5 ^ n : Nat) : Int) := Int.natCast_nonneg (5 ^ n)
    have hm := Int.mul_le_mul_of_nonneg_left hmono hN_nn
    have hre : ((5 ^ n : Nat) : Int) * (4 * kerSkewCount n M MT * (L1 * L2)) =
               4 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * (L1 * L2) := by
      rw [← Int.mul_assoc ((5 ^ n : Nat) : Int) (4 * kerSkewCount n M MT) (L1 * L2),
          ← Int.mul_assoc ((5 ^ n : Nat) : Int) 4 (kerSkewCount n M MT),
          Int.mul_comm ((5 ^ n : Nat) : Int) 4]
    rw [hre] at hm
    exact hm
  have hL1L2_nn : 0 <= L1 * L2 :=
    Int.mul_nonneg (intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
                   (intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hm := Int.mul_le_mul_of_nonneg_left hStep2 (Int.mul_nonneg (by omega : (0 : Int) <= 4) hL1L2_nn)
  have hre : 4 * (L1 * L2) * (4 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * (L1 * L2)) =
             16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L1 * L1) * (L2 * L2)) := by
    let N : Int := ((5 ^ n : Nat) : Int)
    let K : Int := kerSkewCount n M MT
    let Q : Int := L1 * L2
    have hQ : Q * Q = (L1 * L1) * (L2 * L2) := int_mul_sq_split L1 L2
    change 4 * Q * (4 * N * K * Q) = 16 * N * K * ((L1 * L1) * (L2 * L2))
    rw [← hQ]
    have e1 : 4 * Q * (4 * N * K * Q) = (4 * 4) * N * K * (Q * Q) := by
      rw [Int.mul_assoc 4 Q, Int.mul_comm Q (4 * N * K * Q),
          Int.mul_assoc (4 * N * K) Q Q, ← Int.mul_assoc 4 (4 * N * K) (Q * Q),
          ← Int.mul_assoc 4 (4 * N) K, ← Int.mul_assoc 4 4 N]
    rw [e1]
    rfl
  rw [hre] at hm
  exact Int.le_trans hStep1 hm

/-- **MAIN THEOREM 2 (FULL 2D-COSET-SHIFTED SKEW-SYMMETRY ANNIHILATION — ZERO LOSS FOR ALL `(h0, g0)`!)**:
    For EVERY `h0, g0 < 5^n`, EVERY `f : F_5^n → Int`, and ANY additive linear map `M` with adjoint `MT`:
      **`(∑_{h < 5^n} W_spec n f (f5Add n h h0) (f5Add n (M h) g0))^2 <= 16 * 5^n * kerSkewCount n M MT * (L2_f5 n f)^4`**! -/
theorem m03_2d_coset_shift_skew_annihilation_cyc5 (n : Nat) (f : Nat → Int) (M MT : Nat → Nat)
    (h0 g0 : Nat) (hg0 : g0 < 5 ^ n)
    (hM_lt : ∀ x, x < 5 ^ n → M x < 5 ^ n) (hMT_lt : ∀ x, x < 5 ^ n → MT x < 5 ^ n)
    (hM_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y))
    (hadj : ∀ h b, h < 5 ^ n → b < 5 ^ n → f5Dot n (M h) b = f5Dot n h (MT b)) :
    let Phi := intFinSum (fun h => W_spec n f (f5Add n h h0) (f5Add n (M h) g0)) (5 ^ n)
    let L2 := L2_f5 n f
    Phi * Phi <= 16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)) := by
  intro Phi L2
  let f2 : Nat → Int := fun u => f (f5Add n u h0)
  have hL2_eq : L2_f5 n f2 = L2 := intFinSum_f5_translate (fun u => f u * f u) n h0
  have hPhi_eq : Phi = intFinSum (fun h => W_two n f f2 h (f5Add n (M h) g0)) (5 ^ n) := by
    unfold Phi
    apply intFinSum_congr (5 ^ n)
    intro h _
    unfold W_spec W_two dft5
    apply congrArg gnorm
    apply cycFinSum_congr (5 ^ n)
    intro x _
    dsimp only [f2]
    rw [f5Add_assoc]
  have hmain := m03_two_func_affine_skew_annihilation_cyc5 n f f2 M MT g0 hg0 hM_lt hMT_lt hM_add hMT_add hadj
  rw [← hPhi_eq, hL2_eq] at hmain
  exact hmain

/-- **MAIN THEOREM 3 (FULL 2D-COSET VERTICAL-FIBER SUBSPACE CEILING — BRIDGES `#127` TO `#125`)**:
    For ANY 2D coset shift `(h0, g0)` and ANY vertical fiber indicator `H0 : Nat → Bool`:
      **`(∑_{k ∈ H0} ∑_h W_spec n f (h + h0) (M h + g0 + k))^2 <= 16 * |H0|^2 * 5^n * kerSkewCount n M MT * L2^4`**! -/
theorem m03_2d_coset_vertical_fiber_skew_ceiling (n : Nat) (f : Nat → Int) (M MT : Nat → Nat)
    (H0 : Nat → Bool) (h0 g0 : Nat)
    (hM_lt : ∀ x, x < 5 ^ n → M x < 5 ^ n) (hMT_lt : ∀ x, x < 5 ^ n → MT x < 5 ^ n)
    (hM_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y))
    (hadj : ∀ h b, h < 5 ^ n → b < 5 ^ n → f5Dot n (M h) b = f5Dot n h (MT b)) :
    let S := intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec n f (f5Add n h h0) (f5Add n (M h) (f5Add n g0 k))) (5 ^ n) else 0) (5 ^ n)
    let C0 := card1D n H0
    let L2 := L2_f5 n f
    S * S <= 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)) := by
  intro S C0 L2
  let phi : Nat → Int := fun k => intFinSum (fun h => W_spec n f (f5Add n h h0) (f5Add n (M h) (f5Add n g0 k))) (5 ^ n)
  let ind0 : Nat → Int := fun k => if H0 k then 1 else 0
  have hcs := int_cs_2d (fun _ k => ind0 k) (fun _ k => ind0 k * phi k) 1 (5 ^ n)
  have hL : intFinSum (fun _ => intFinSum (fun k => ind0 k * (ind0 k * phi k)) (5 ^ n)) 1 = S := by
    simp only [intFinSum, Int.zero_add]
    unfold S ind0 phi
    apply intFinSum_congr (5 ^ n)
    intro k _
    cases H0 k <;> simp
  have hA : intFinSum (fun _ => intFinSum (fun k => ind0 k * ind0 k) (5 ^ n)) 1 = C0 := by
    simp only [intFinSum, Int.zero_add]
    unfold C0 card1D ind0
    apply intFinSum_congr (5 ^ n)
    intro k _
    cases H0 k <;> simp
  have hB_le : intFinSum (fun _ => intFinSum (fun k => (ind0 k * phi k) * (ind0 k * phi k)) (5 ^ n)) 1 <=
               C0 * (16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2))) := by
    simp only [intFinSum, Int.zero_add]
    unfold C0 card1D ind0
    rw [← intFinSum_mul_right]
    apply intFinSum_mono (5 ^ n)
    intro k _
    cases H0 k
    · simp
    · simp only [ite_true, Int.one_mul]
      exact m03_2d_coset_shift_skew_annihilation_cyc5 n f M MT h0 (f5Add n g0 k) (f5Add_lt n g0 k) hM_lt hMT_lt hM_add hMT_add hadj
  rw [hL, hA] at hcs
  have hC0_nn : 0 <= C0 := intFinSum_nonneg (5 ^ n) (fun k _ => by cases H0 k <;> simp)
  have hm := Int.mul_le_mul_of_nonneg_left hB_le hC0_nn
  have hre : C0 * (C0 * (16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)))) =
             16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)) := by
    let R : Int := ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2))
    have h1 : 16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)) = 16 * R := by
      unfold R
      rw [Int.mul_assoc 16, Int.mul_assoc 16]
    have h2 : 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L2 * L2) * (L2 * L2)) =
              16 * (C0 * C0) * R := by
      unfold R
      rw [Int.mul_assoc (16 * (C0 * C0)), Int.mul_assoc (16 * (C0 * C0))]
    rw [h1, h2, ← Int.mul_assoc C0 C0 (16 * R), ← Int.mul_assoc (C0 * C0) 16 R, Int.mul_comm (C0 * C0) 16]
  rw [hre] at hm
  exact Int.le_trans hcs hm

/-! ### Part 3: Concrete Non-Vacuity & Exact Sharpness Witnesses -/

private theorem intFinSum_const (c : Int) : ∀ m, intFinSum (fun _ => c) m = (m : Int) * c
  | 0 => by simp [intFinSum]
  | m + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c m, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

private theorem cycFinSum_zero : ∀ k, cycFinSum (fun _ => cZero) k = cZero
  | 0 => rfl
  | k + 1 => by simp [cycFinSum, cycFinSum_zero k, cAdd_zero_left]

private theorem cycFinSum_split_5_25 (g : Nat → Cyc5)
    (hz : ∀ x, 5 <= x → x < 25 → g x = cZero) :
    cycFinSum g 25 = cycFinSum g 5 := by
  have hstep : ∀ k, 5 <= k → k <= 25 → cycFinSum g k = cycFinSum g 5 := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ r ihr =>
      by_cases h5 : r < 5
      · have hr : r + 1 = 5 := by omega
        rw [hr]
      · simp only [cycFinSum]
        rw [ihr (by omega) (by omega), hz r (by omega) (by omega)]
        have hadd0 : ∀ u : Cyc5, cAdd u cZero = u := fun u => by cases u; simp [cAdd, cZero]
        exact hadd0 _
  exact hstep 25 (by omega) (by omega)

private theorem W_spec_lagrangian_f5_2 (h g : Nat) (hh : h < 25) :
    W_spec 2 (fun x => if x < 5 then 1 else 0) h g = if h < 5 ∧ g % 5 = 0 then 100 else 0 := by
  let f : Nat → Int := fun x => if x < 5 then 1 else 0
  unfold W_spec W_two dft5
  change gnorm (cycFinSum (fun x => cScale (f x * f (f5Add 2 x h)) (zetaPow (f5Dot 2 g x))) 25) = _
  by_cases hh5 : h < 5
  · have hzero : ∀ x, 5 <= x → x < 25 →
        cScale (f x * f (f5Add 2 x h)) (zetaPow (f5Dot 2 g x)) = cZero := by
      intro x hx _
      have hfx : f x = 0 := by dsimp [f]; simp [Nat.not_lt.mpr hx]
      rw [hfx, Int.zero_mul]
      cases zetaPow (f5Dot 2 g x)
      simp [cScale, cZero]
    rw [cycFinSum_split_5_25 _ hzero]
    have hlow : ∀ x, x < 5 →
        cScale (f x * f (f5Add 2 x h)) (zetaPow (f5Dot 2 g x)) = zetaPow ((g % 5) * x) := by
      intro x hx
      have hadd_lt : f5Add 2 x h < 5 := by
        simp only [f5Add]
        have hxdiv : x / 5 = 0 := Nat.div_eq_of_lt hx
        have hhdiv : h / 5 = 0 := Nat.div_eq_of_lt hh5
        rw [hxdiv, hhdiv]
        simp
        exact Nat.mod_lt _ (by omega)
      have hfx : f x = 1 := by dsimp [f]; simp [hx]
      have hfxh : f (f5Add 2 x h) = 1 := by dsimp [f]; simp [hadd_lt]
      have hdot : f5Dot 2 g x = ((g % 5) * x) % 5 := by
        simp only [f5Dot]
        have hxdiv : x / 5 = 0 := Nat.div_eq_of_lt hx
        have hxmod : x % 5 = x := Nat.mod_eq_of_lt hx
        rw [hxdiv, hxmod]
        simp
      rw [hfx, hfxh, Int.one_mul, hdot]
      have hscale1 : ∀ u : Cyc5, cScale 1 u = u := fun u => by cases u; simp [cScale]
      rw [hscale1]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hlow]
    have hg5 := Nat.mod_lt g (by omega : 0 < 5)
    match g % 5, hg5 with
    | 0, _ => simp [hh5, cycFinSum, zetaPow, cAdd, cZero, gnorm, cMul, cConj, cTrace]
    | 1, _ => simp [cycFinSum, zetaPow, cAdd, cZero, gnorm, cMul, cConj, cTrace]
    | 2, _ => simp [cycFinSum, zetaPow, cAdd, cZero, gnorm, cMul, cConj, cTrace]
    | 3, _ => simp [cycFinSum, zetaPow, cAdd, cZero, gnorm, cMul, cConj, cTrace]
    | 4, _ => simp [cycFinSum, zetaPow, cAdd, cZero, gnorm, cMul, cConj, cTrace]
    | _ + 5, hg' => omega
  · have hall : ∀ x, x < 25 →
        cScale (f x * f (f5Add 2 x h)) (zetaPow (f5Dot 2 g x)) = cZero := by
      intro x _
      by_cases hx5 : x < 5
      · have hadd_ge : 5 <= f5Add 2 x h := by
          simp only [f5Add]
          have hxdiv : x / 5 = 0 := Nat.div_eq_of_lt hx5
          have hhdiv_lt : h / 5 < 5 := by omega
          rw [hxdiv]
          simp only [Nat.zero_mod, Nat.zero_add]
          rw [Nat.mod_eq_of_lt hhdiv_lt]
          omega
        have hfxh : f (f5Add 2 x h) = 0 := by dsimp [f]; simp [Nat.not_lt.mpr hadd_ge]
        rw [hfxh, Int.mul_zero]
        cases zetaPow (f5Dot 2 g x)
        simp [cScale, cZero]
      · have hfx : f x = 0 := by dsimp [f]; simp [hx5]
        rw [hfx, Int.zero_mul]
        cases zetaPow (f5Dot 2 g x)
        simp [cScale, cZero]
    rw [cycFinSum_congr 25 hall, cycFinSum_zero]
    simp [hh5, gnorm, cMul, cConj, cTrace, cZero]

/-- Non-vacuity and exact sharpness witness for ALL THREE main theorems on `F_5^2` (`n = 2`):
    The strictly skew-symmetric symplectic operator `J(x0, x1) = (4*x1, x0)` with adjoint
    `JT(x0, x1) = (x1, 4*x0)` satisfies all linearity/adjointness hypotheses with maximal
    skew-kernel collapse `kerSkewCount 2 J JT = 1`, while the genuinely distinct Lagrangian
    coset indicators `f1 = 1_V` (`V = F_5 × {0}`) and `f2(u) = f1(u + h0)` (`f1 0 = 1 ≠ 0 = f2 0`),
    nonzero 2D coset shift `(h0, g0) = (5, 9)` (`h0 = (0, 1) ≠ 0`, `g0 = (4, 1) ≠ 0`), and
    vertical fiber `H0 = 1_{V^⊥}` (`card1D = 5`) attain **EXACT EQUALITY** simultaneously in:
    - Main Theorem 1 (two distinct functions, nonzero `g0`): `500^2 = 16 * 25 * 1 * (5^2 * 5^2)`;
    - Main Theorem 2 (full nonzero 2D coset shift `(h0, g0)`): `500^2 = 16 * 25 * 1 * 5^4`;
    - Main Theorem 3 (2D-coset vertical-fiber ceiling): `2500^2 = 16 * 5^2 * 25 * 1 * 5^4`. -/
theorem nonvacuity_m03_2d_coset_sharp_lagrangian_f5_2 :
    ∃ (f1 f2 : Nat → Int) (M MT : Nat → Nat) (H0 : Nat → Bool) (h0 g0 : Nat),
      f1 0 ≠ f2 0 ∧ h0 ≠ 0 ∧ g0 ≠ 0 ∧ h0 < 5 ^ 2 ∧ g0 < 5 ^ 2 ∧
      (∀ x, x < 5 ^ 2 → M x < 5 ^ 2) ∧
      (∀ x, x < 5 ^ 2 → MT x < 5 ^ 2) ∧
      (∀ x y, x < 5 ^ 2 → y < 5 ^ 2 → M (f5Add 2 x y) = f5Add 2 (M x) (M y)) ∧
      (∀ x y, x < 5 ^ 2 → y < 5 ^ 2 → MT (f5Add 2 x y) = f5Add 2 (MT x) (MT y)) ∧
      (∀ h b, h < 5 ^ 2 → b < 5 ^ 2 → f5Dot 2 (M h) b = f5Dot 2 h (MT b)) ∧
      kerSkewCount 2 M MT = 1 ∧
      card1D 2 H0 = 5 ∧
      L2_f5 2 f1 = 5 ∧
      L2_f5 2 f2 = 5 ∧
      (let Phi1 := intFinSum (fun h => W_two 2 f1 f2 h (f5Add 2 (M h) g0)) (5 ^ 2)
       let L1 := L2_f5 2 f1
       let L2 := L2_f5 2 f2
       Phi1 = 500 ∧
       Phi1 * Phi1 = 16 * ((5 ^ 2 : Nat) : Int) * kerSkewCount 2 M MT * ((L1 * L1) * (L2 * L2))) ∧
      (let Phi2 := intFinSum (fun h => W_spec 2 f1 (f5Add 2 h h0) (f5Add 2 (M h) g0)) (5 ^ 2)
       let L1 := L2_f5 2 f1
       Phi2 = 500 ∧
       Phi2 * Phi2 = 16 * ((5 ^ 2 : Nat) : Int) * kerSkewCount 2 M MT * ((L1 * L1) * (L1 * L1))) ∧
      (let S := intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec 2 f1 (f5Add 2 h h0) (f5Add 2 (M h) (f5Add 2 g0 k))) (5 ^ 2) else 0) (5 ^ 2)
       let C0 := card1D 2 H0
       let L1 := L2_f5 2 f1
       S = 2500 ∧
       S * S = 16 * (C0 * C0) * ((5 ^ 2 : Nat) : Int) * kerSkewCount 2 M MT * ((L1 * L1) * (L1 * L1))) := by
  let f1 : Nat → Int := fun x => if x < 5 then 1 else 0
  let f2 : Nat → Int := fun u => f1 (f5Add 2 u 5)
  let M : Nat → Nat := fun x => (4 * (x / 5)) % 5 + 5 * (x % 5)
  let MT : Nat → Nat := fun x => (x / 5) % 5 + 5 * ((4 * (x % 5)) % 5)
  let H0 : Nat → Bool := fun k => decide (k % 5 = 0)
  have hker : kerSkewCount 2 M MT = 1 := by decide
  have hC0 : card1D 2 H0 = 5 := by decide
  have hL1 : L2_f5 2 f1 = 5 := by decide
  have hL2 : L2_f5 2 f2 = 5 := by
    have htr : L2_f5 2 f2 = L2_f5 2 f1 := intFinSum_f5_translate (fun u => f1 u * f1 u) 2 5
    rw [htr, hL1]
  have hphi_eval : ∀ g', g' % 5 = 4 →
      intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) g')) 25 = 500 := by
    intro g' hg'
    have hterm : ∀ h, h < 25 → W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) g') = if 20 <= h then 100 else 0 := by
      intro h hh
      rw [W_spec_lagrangian_f5_2 (f5Add 2 h 5) _ (f5Add_lt 2 h 5)]
      have hshift_eq : f5Add 2 h 5 = h % 5 + 5 * ((h / 5 + 1) % 5) := by
        simp only [f5Add]
        have hdiv_lt : h / 5 < 5 := by omega
        rw [Nat.mod_eq_of_lt hdiv_lt]
        omega
      by_cases hh20 : 20 <= h
      · have hdiv4 : h / 5 = 4 := by omega
        have hlt5 : f5Add 2 h 5 < 5 := by
          rw [hshift_eq, hdiv4]
          omega
        have hmod0 : f5Add 2 (M h) g' % 5 = 0 := by
          simp only [f5Add, M]
          rw [hdiv4, Nat.add_mul_mod_self_left, hg']
          omega
        simp [hh20, hlt5, hmod0]
      · have hge5 : ¬ (f5Add 2 h 5 < 5) := by
          rw [hshift_eq]
          omega
        simp [hh20, hge5]
    rw [intFinSum_congr 25 hterm]
    decide
  have hPhi2 : intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) 9)) (5 ^ 2) = 500 :=
    hphi_eval 9 rfl
  have hPhi1 : intFinSum (fun h => W_two 2 f1 f2 h (f5Add 2 (M h) 9)) (5 ^ 2) = 500 := by
    have heq : intFinSum (fun h => W_two 2 f1 f2 h (f5Add 2 (M h) 9)) (5 ^ 2) =
               intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) 9)) (5 ^ 2) := by
      apply intFinSum_congr (5 ^ 2)
      intro h _
      unfold W_spec W_two dft5
      apply congrArg gnorm
      apply cycFinSum_congr (5 ^ 2)
      intro x _
      dsimp only [f2]
      rw [f5Add_assoc]
    rw [heq, hPhi2]
  have hf_ne : f1 0 ≠ f2 0 := by decide
  refine ⟨f1, f2, M, MT, H0, 5, 9, hf_ne, by omega, by omega, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, hker, hC0, hL1, hL2, ?_, ?_, ?_⟩
  · intro x hx; dsimp [M]; omega
  · intro x hx; dsimp [MT]; omega
  · intro x y hx hy
    have hx' : x < 25 := hx
    have hy' : y < 25 := hy
    dsimp [M, f5Add]
    have hmod_add : ∀ a b, (a % 5 + 5 * b) % 5 = a % 5 := fun a b => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv_add : ∀ a b, (a % 5 + 5 * b) / 5 = b := fun a b => by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hdiv_add, hmod_add, hmod_add, hmod_add, hdiv_add, hdiv_add]
    omega
  · intro x y hx hy
    have hx' : x < 25 := hx
    have hy' : y < 25 := hy
    dsimp [MT, f5Add]
    have hmod_add : ∀ a b, (a % 5 + 5 * b) % 5 = a % 5 := fun a b => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv_add : ∀ a b, (a % 5 + 5 * b) / 5 = b := fun a b => by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hdiv_add, hmod_add, hmod_add, hmod_add, hdiv_add, hdiv_add]
    simp only [Nat.mod_mod]
    omega
  · intro h b hh hb
    have hh' : h < 25 := hh
    have hb' : b < 25 := hb
    dsimp [M, MT, f5Dot]
    have h1 : h / 5 < 5 := by omega
    have b1 : b / 5 < 5 := by omega
    have hr1 : ((4 * (h / 5)) % 5 + 5 * (h % 5)) % 5 = (4 * (h / 5)) % 5 := by omega
    have hd1 : ((4 * (h / 5)) % 5 + 5 * (h % 5)) / 5 = h % 5 := by omega
    have hr2 : ((b / 5) % 5 + 5 * ((4 * (b % 5)) % 5)) % 5 = (b / 5) % 5 := by omega
    have hd2 : ((b / 5) % 5 + 5 * ((4 * (b % 5)) % 5)) / 5 = (4 * (b % 5)) % 5 := by omega
    rw [hr1, hd1, hr2, hd2]
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt b1]
    rw [Nat.add_mod, Nat.add_mod (h % 5 * (b / 5))]
    simp only [Nat.mod_mod]
    have hm1 : (4 * (h / 5)) % 5 * (b % 5) % 5 = (4 * (h / 5) * (b % 5)) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm3 : (h / 5) * ((4 * (b % 5)) % 5) % 5 = ((h / 5) * (4 * (b % 5))) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod (4 * (b % 5)), ← Nat.mul_mod]
    rw [hm1, hm3, ← Nat.add_mod, ← Nat.add_mod]
    congr 1
    have hc : 4 * (h / 5) * (b % 5) = (h / 5) * (4 * (b % 5)) := by
      rw [Nat.mul_comm 4 (h / 5), Nat.mul_assoc]
    rw [hc, Nat.add_comm]
  · dsimp only
    rw [hPhi1, hker, hL1, hL2]
    exact ⟨rfl, by decide⟩
  · dsimp only
    rw [hPhi2, hker, hL1]
    exact ⟨rfl, by decide⟩
  · have hS : intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) (f5Add 2 9 k))) (5 ^ 2) else 0) (5 ^ 2) = 2500 := by
      have hterm : ∀ k, k < 25 →
          (if H0 k then intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) (f5Add 2 9 k))) 25 else 0) =
          (if H0 k then 500 else 0) := by
        intro k _
        by_cases hk0 : k % 5 = 0
        · have hH : H0 k = true := by dsimp [H0]; simp [hk0]
          have hg' : f5Add 2 9 k % 5 = 4 := by
            simp only [f5Add]
            rw [Nat.add_mul_mod_self_left, hk0]
          rw [hH]
          simp [hphi_eval (f5Add 2 9 k) hg']
        · have hH : H0 k = false := by dsimp [H0]; simp [hk0]
          rw [hH]
          simp
      change intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec 2 f1 (f5Add 2 h 5) (f5Add 2 (M h) (f5Add 2 9 k))) 25 else 0) 25 = 2500
      rw [intFinSum_congr 25 hterm]
      decide
    dsimp only
    rw [hS, hC0, hker, hL1]
    exact ⟨rfl, by decide⟩

/-- All-dimension non-vacuity and exact sharpness witness (`∀ n : Nat`):
    For `f1 = f2 = const 1`, `M = MT = const 0`, `H0 = (· == 0)`, and `(h0, g0) = (0, 0)`,
    all hypotheses of Main Theorems 1, 2, and 3 hold simultaneously and every inequality is
    attained with exact equality in every dimension `n : Nat`. -/
theorem nonvacuity_m03_2d_coset_all_dim_sharp_const (n : Nat) :
    ∃ (f1 f2 : Nat → Int) (M MT : Nat → Nat) (H0 : Nat → Bool) (h0 g0 : Nat),
      h0 < 5 ^ n ∧ g0 < 5 ^ n ∧
      (∀ x, x < 5 ^ n → M x < 5 ^ n) ∧
      (∀ x, x < 5 ^ n → MT x < 5 ^ n) ∧
      (∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y)) ∧
      (∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y)) ∧
      (∀ h b, h < 5 ^ n → b < 5 ^ n → f5Dot n (M h) b = f5Dot n h (MT b)) ∧
      (let Phi1 := intFinSum (fun h => W_two n f1 f2 h (f5Add n (M h) g0)) (5 ^ n)
       let L1 := L2_f5 n f1
       let L2 := L2_f5 n f2
       Phi1 * Phi1 = 16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L1 * L1) * (L2 * L2))) ∧
      (let Phi2 := intFinSum (fun h => W_spec n f1 (f5Add n h h0) (f5Add n (M h) g0)) (5 ^ n)
       let L1 := L2_f5 n f1
       Phi2 * Phi2 = 16 * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L1 * L1) * (L1 * L1))) ∧
      (let S := intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec n f1 (f5Add n h h0) (f5Add n (M h) (f5Add n g0 k))) (5 ^ n) else 0) (5 ^ n)
       let C0 := card1D n H0
       let L1 := L2_f5 n f1
       S * S = 16 * (C0 * C0) * ((5 ^ n : Nat) : Int) * kerSkewCount n M MT * ((L1 * L1) * (L1 * L1))) := by
  let f : Nat → Int := fun _ => 1
  let M : Nat → Nat := fun _ => 0
  let H0 : Nat → Bool := fun k => decide (k = 0)
  let N : Int := ((5 ^ n : Nat) : Int)
  have h5pos : 0 < 5 ^ n := Nat.pow_pos (by omega)
  have hM0_add : f5Add n 0 0 = 0 := f5Add_zero_right n 0 h5pos
  have hM0_sub : f5Sub n 0 0 = 0 := by
    unfold f5Sub
    have hneg0 : f5Neg n 0 = 0 := by
      have h1 := f5Add_neg_self n 0
      rw [f5Add_comm, f5Add_zero_right n (f5Neg n 0) (f5Neg_lt n 0)] at h1
      exact h1
    rw [hneg0, hM0_add]
  have hf5Dot0 : ∀ m y, f5Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; unfold f5Dot; simp [ih]
  have hL2 : L2_f5 n f = N := by
    unfold L2_f5 f
    simp only [Int.one_mul]
    rw [intFinSum_const, Int.mul_one]
  have hker : kerSkewCount n M M = N := by
    unfold kerSkewCount M
    simp only [hM0_sub, ite_true]
    rw [intFinSum_const, Int.mul_one]
  have hC0 : card1D n H0 = 1 := by
    unfold card1D H0
    have hsum0 : ∀ m, 0 < m → intFinSum (fun x => if decide (x = 0) = true then (1 : Int) else 0) m = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        simp only [intFinSum]
        by_cases hr0 : r = 0
        · subst hr0; simp [intFinSum]
        · rw [ihr (by omega)]
          simp [hr0]
    exact hsum0 (5 ^ n) h5pos
  have hW0 : ∀ h, W_two n f f h 0 = 4 * (N * N) := by
    intro h
    unfold W_two dft5 f
    have hdft : cycFinSum (fun x => cScale (1 * 1) (zetaPow (f5Dot n 0 x))) (5 ^ n) = ⟨N, 0, 0, 0, 0⟩ := by
      have hconst : ∀ m, cycFinSum (fun x => cScale (1 * 1) (zetaPow (f5Dot n 0 x))) m = ⟨(m : Int), 0, 0, 0, 0⟩ := by
        intro m
        induction m with
        | zero => rfl
        | succ r ihr =>
          simp only [cycFinSum]
          rw [ihr, hf5Dot0]
          simp [zetaPow, cScale, cAdd, Int.natCast_add]
      exact hconst (5 ^ n)
    rw [hdft]
    simp only [gnorm, cMul, cConj, cTrace, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
  have hPhi1 : intFinSum (fun h => W_two n f f h (f5Add n (M h) 0)) (5 ^ n) = 4 * (N * (N * N)) := by
    have hcongr : ∀ h, h < 5 ^ n → W_two n f f h (f5Add n (M h) 0) = 4 * (N * N) := by
      intro h _
      dsimp [M]
      rw [hM0_add, hW0]
    rw [intFinSum_congr (5 ^ n) hcongr, intFinSum_const]
    rw [← Int.mul_assoc, Int.mul_comm N 4, Int.mul_assoc 4 N (N * N)]
  have hPhi2 : intFinSum (fun h => W_spec n f (f5Add n h 0) (f5Add n (M h) 0)) (5 ^ n) = 4 * (N * (N * N)) := by
    have hcongr : ∀ h, h < 5 ^ n → W_spec n f (f5Add n h 0) (f5Add n (M h) 0) = 4 * (N * N) := by
      intro h _
      dsimp [W_spec, M]
      rw [hM0_add, hW0]
    rw [intFinSum_congr (5 ^ n) hcongr, intFinSum_const]
    rw [← Int.mul_assoc, Int.mul_comm N 4, Int.mul_assoc 4 N (N * N)]
  have hS : intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec n f (f5Add n h 0) (f5Add n (M h) (f5Add n 0 k))) (5 ^ n) else 0) (5 ^ n) =
            4 * (N * (N * N)) := by
    have hsum0 : ∀ m, 0 < m →
        intFinSum (fun k => if H0 k then intFinSum (fun h => W_spec n f (f5Add n h 0) (f5Add n (M h) (f5Add n 0 k))) (5 ^ n) else 0) m =
        intFinSum (fun h => W_spec n f (f5Add n h 0) (f5Add n (M h) (f5Add n 0 0))) (5 ^ n) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        simp only [intFinSum]
        by_cases hr0 : r = 0
        · subst hr0; simp [intFinSum, H0]
        · rw [ihr (by omega)]
          have hHf : H0 r = false := by dsimp [H0]; simp [hr0]
          simp [hHf]
    rw [hsum0 (5 ^ n) h5pos, hM0_add, hPhi2]
  have hpow_eq : (4 * (N * (N * N))) * (4 * (N * (N * N))) = 16 * N * N * ((N * N) * (N * N)) := by
    have h1 : (4 * (N * (N * N))) * (4 * (N * (N * N))) = (4 * 4) * ((N * (N * N)) * (N * (N * N))) := by
      rw [Int.mul_assoc 4, Int.mul_comm (N * (N * N)) (4 * (N * (N * N))),
          Int.mul_assoc 4 (N * (N * N)) (N * (N * N)), ← Int.mul_assoc 4 4]
    have h2 : (N * (N * N)) * (N * (N * N)) = (N * N) * ((N * N) * (N * N)) := by
      rw [Int.mul_assoc N (N * N) (N * (N * N)), ← Int.mul_assoc (N * N) N (N * N),
          Int.mul_comm (N * N) N, Int.mul_assoc N (N * N) (N * N), ← Int.mul_assoc N N]
    rw [h1, h2]
    change 16 * ((N * N) * ((N * N) * (N * N))) = 16 * N * N * ((N * N) * (N * N))
    rw [Int.mul_assoc 16 N N, Int.mul_assoc 16 (N * N)]
  refine ⟨f, f, M, M, H0, 0, 0, h5pos, h5pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact h5pos
  · intro _ _; exact h5pos
  · intro _ _ _ _; exact hM0_add.symm
  · intro _ _ _ _; exact hM0_add.symm
  · intro h b _ _; dsimp [M]; rw [hf5Dot0, f5Dot_comm, hf5Dot0]
  · dsimp only
    rw [hPhi1, hker, hL2]
    exact hpow_eq
  · dsimp only
    rw [hPhi2, hker, hL2]
    exact hpow_eq
  · dsimp only
    rw [hS, hC0, hker, hL2]
    rw [Int.mul_one, Int.mul_one]
    exact hpow_eq

end Erdos142.M03_2DCosetSkewAnnihilation
