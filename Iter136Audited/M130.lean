set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M130 — Two-Function Skew-Symmetry Annihilation & Quadratic Potential Integration on `F_7^n`

- **Original atlas filename:** `M04_F7n_SkewSymmetry_BilinearAnnihilationCore.lean`
- **Namespace:** `Erdos142.M04_F7n_SkewSymmetryAnnihilation`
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
`structure Cyc7`, `unfold f7Add` / `f7Neg` leaving nested recursive calls un-unfolded, a
Mathlib-only `push_cast` call in `f7_char_orthog_trace`, rewrite ordering (`eb` before `eah`)
and unguided `grind` scaling steps inside `m04_f7n_two_func_skew_annihilation_cyc7`, and slow
`grind` saturation over 7-component `Cyc7` ring identities. No mathematical defects were found
in any of the 59 original theorem statements. All 59 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, together with 6 supplementary
theorems (`c7Conj_mul`, `c7Mul_zeta1_eq_shift`, `gnorm7_shift`,
`nonvacuity_m04_f7_2_strict_skew_sym`, `nonvacuity_m04_f7_all_dim_sharp_const`, and
`nonvacuity_m04_f7_1_quad_potential`) refactoring the `Z[ζ_7]` core for fast kernel checking
and establishing concrete non-vacuity and all-dimension exact sharpness of the main theorems.

**Exact formal boundary:** This module formalizes in exact integer and `Z[ζ_7]` arithmetic:
(1) `F_7^n` additive/dot-product algebra, `Z[ζ_7]` Galois trace/norm bounds
(`c7Trace u ^ 2 <= 6 * gnorm7 u` via the exact 15-square sum-of-squares identity and
`x * y * c7Trace (zeta7Pow r) <= 3 * (x^2 + y^2)`), and base-7 character orthogonality;
(2) the two-function `F_7^n` skew-symmetry annihilation bound
`Phi^2 <= 36 * 7^n * kerSkew7 n M MT * (L2_f7 n f1)^2 * (L2_f7 n f2)^2` for every dimension
`n`, any `f1, f2 : F_7^n → Int`, any additive linear map `M` with adjoint `MT`, and any
frequency shift `g0 < 7^n`;
(3) the 2D-coset corollary `(∑_h W_spec7 n f (h + h0) (M h + g0))^2 <= 36 * 7^n * kerSkew7 n M MT * L2(f)^4`;
and (4) exact symmetry of `M` on `V = ker(M - MT)` together with the characteristic-7
quadratic potential integration law for `Q(u) = (4 * ⟨M u, u⟩) % 7` (`2 * 4 ≡ 1 mod 7`).
This formalizes the skew-symmetry annihilation and quadratic-potential integration step of the
Gowers `U^3(F_7^n)` inverse framework; it does not formalize Bogolyubov–Ruzsa / Freiman
linearity extraction, higher-order `U^4(F_7^n)` inverse theory, 5-AP counting bounds, or any
density bound for `r_k(N)`.
-/

namespace Erdos142.M04_F7n_SkewSymmetryAnnihilation

/-! ### Part 1: Finite Sums over `Int`, 2D CS, `F_7^n` Arithmetic & `Z[ζ_7]` Ring -/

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

theorem intFinSum_base7_split (f : Nat → Int) :
    ∀ m, intFinSum f (7 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (7 * m + k) = intFinSum f (7 * m) + intFinSum (fun r => f (r + 7 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 7 * m + (r + 1) = (7 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (7 * m)]
        omega
    rw [Nat.mul_succ, hs 7, intFinSum_base7_split f m, ← intFinSum_add]
    apply intFinSum_congr 7
    intro r _
    simp [intFinSum]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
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
            have hre : (-S) * (-S) = S * S := by simp [Int.neg_mul, Int.mul_neg]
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

def f7Sub (n x y : Nat) : Nat := f7Add n x (f7Neg n y)

def f7Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 7) * (y % 7) + f7Dot n (x / 7) (y / 7)) % 7

theorem f7Add_lt : ∀ n x y, f7Add n x y < 7 ^ n
  | 0, _, _ => by simp [f7Add]
  | n + 1, x, y => by
    unfold f7Add
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 7 + y % 7) (by omega : 0 < 7)
    have ih := f7Add_lt n (x / 7) (y / 7)
    have hmul := Nat.mul_le_mul_left 7 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f7Neg_lt : ∀ n x, f7Neg n x < 7 ^ n
  | 0, _ => by simp [f7Neg]
  | n + 1, x => by
    unfold f7Neg
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (7 - x % 7) (by omega : 0 < 7)
    have ih := f7Neg_lt n (x / 7)
    have hmul := Nat.mul_le_mul_left 7 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f7Add_zero_right : ∀ n x, x < 7 ^ n → f7Add n x 0 = x
  | 0, x, hx => by
    simp only [f7Add, Nat.pow_zero] at hx ⊢
    omega
  | n + 1, x, hx => by
    unfold f7Add
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f7Add_zero_right n (x / 7) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 7
    omega

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f7Add
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem f7Add_assoc : ∀ n x y z, f7Add n (f7Add n x y) z = f7Add n x (f7Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f7Add]
    have hm1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 7 + z % 7) % 7 + 7 * f7Add n (y / 7) (z / 7)) % 7 = (y % 7 + z % 7) % 7 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 7 + z % 7) % 7 + 7 * f7Add n (y / 7) (z / 7)) / 7 = f7Add n (y / 7) (z / 7) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f7Add_assoc n (x / 7) (y / 7) (z / 7)]
    congr 1
    omega

theorem f7Add_neg_self : ∀ n x, f7Add n x (f7Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Add, f7Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f7Add_neg_self n (x / 7)]
    have hlt := Nat.mod_lt x (by omega : 0 < 7)
    have h0 : (x % 7 + (7 - x % 7) % 7) % 7 = 0 := by omega
    rw [h0]

theorem f7Sub_add_cancel (n x y : Nat) (hx : x < 7 ^ n) : f7Add n (f7Sub n x y) y = x := by
  unfold f7Sub
  rw [f7Add_assoc, f7Add_comm n (f7Neg n y) y, f7Add_neg_self, f7Add_zero_right n x hx]

theorem f7Add_sub_cancel (n x y : Nat) (hx : x < 7 ^ n) : f7Sub n (f7Add n x y) y = x := by
  unfold f7Sub
  rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n x hx]

theorem f7Neg_add (n a b : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) :
    f7Neg n (f7Add n a b) = f7Add n (f7Neg n a) (f7Neg n b) := by
  have _ := ha
  have _ := hb
  have h1 : f7Add n (f7Add n a b) (f7Add n (f7Neg n a) (f7Neg n b)) = 0 := by
    rw [f7Add_assoc, ← f7Add_assoc n b (f7Neg n a), f7Add_comm n b (f7Neg n a),
        f7Add_assoc n (f7Neg n a) b (f7Neg n b), f7Add_neg_self,
        f7Add_zero_right n _ (f7Neg_lt n a), f7Add_neg_self]
  have h2 : f7Add n (f7Neg n (f7Add n a b)) (f7Add n (f7Add n a b) (f7Add n (f7Neg n a) (f7Neg n b))) =
            f7Neg n (f7Add n a b) := by
    rw [h1, f7Add_zero_right n _ (f7Neg_lt n _)]
  rw [← f7Add_assoc, f7Add_comm n (f7Neg n _) _, f7Add_neg_self, f7Add_comm,
      f7Add_zero_right n _ (f7Add_lt n _ _)] at h2
  exact h2.symm

theorem f7Neg_neg (n a : Nat) (ha : a < 7 ^ n) : f7Neg n (f7Neg n a) = a := by
  have h1 : f7Add n (f7Neg n (f7Neg n a)) (f7Add n (f7Neg n a) a) = f7Neg n (f7Neg n a) := by
    rw [f7Add_comm n (f7Neg n a) a, f7Add_neg_self, f7Add_zero_right n _ (f7Neg_lt n _)]
  rw [← f7Add_assoc, f7Add_comm n (f7Neg n (f7Neg n a)), f7Add_neg_self, f7Add_comm,
      f7Add_zero_right n a ha] at h1
  exact h1.symm

theorem f7Dot_comm : ∀ n x y, f7Dot n x y = f7Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f7Dot
    rw [Nat.mul_comm (x % 7) (y % 7), f7Dot_comm n (x / 7) (y / 7)]

theorem f7Dot_add_right : ∀ n g x y, f7Dot n g (f7Add n x y) = (f7Dot n g x + f7Dot n g y) % 7
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    simp only [f7Dot, f7Add]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f7Dot_add_right n (g / 7) (x / 7) (y / 7)]
    rw [Nat.add_mod, Nat.mul_mod (g % 7), Nat.mod_mod (x % 7 + y % 7), ← Nat.mul_mod,
        Nat.mod_mod (f7Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 7 * (x % 7) + _) % 7), Nat.mod_mod,
        Nat.mod_mod (g % 7 * (y % 7) + _), ← Nat.add_mod]
    congr 1
    rw [Nat.mul_add]
    omega

theorem f7Dot_add_left (n g1 g2 x : Nat) :
    f7Dot n (f7Add n g1 g2) x = (f7Dot n g1 x + f7Dot n g2 x) % 7 := by
  rw [f7Dot_comm, f7Dot_add_right, f7Dot_comm n x g1, f7Dot_comm n x g2]

theorem f7Dot_neg_swap : ∀ m a b, f7Dot m (f7Neg m a) b = f7Dot m a (f7Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    simp only [f7Dot, f7Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, f7Dot_neg_swap q]
    have ha := Nat.mod_lt a (by omega : 0 < 7)
    have hb := Nat.mod_lt b (by omega : 0 < 7)
    have h2 : ((7 - a % 7) % 7 * (b % 7)) % 7 = ((a % 7) * ((7 - b % 7) % 7)) % 7 := by
      have h7 : ∀ u v : Fin 7, ((7 - u.val) % 7 * v.val) % 7 = (u.val * ((7 - v.val) % 7)) % 7 := by decide
      exact h7 ⟨a % 7, ha⟩ ⟨b % 7, hb⟩
    rw [Nat.add_mod, h2, ← Nat.add_mod]

theorem f7Dot_neg_left (n g x : Nat) : (f7Dot n (f7Neg n g) x + f7Dot n g x) % 7 = 0 := by
  rw [← f7Dot_add_left, f7Add_comm, f7Add_neg_self]
  have hz : ∀ m y, f7Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; unfold f7Dot; simp [ih]
  rw [hz]

theorem intFinSum_f7_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f7Add n x a)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, _ => by simp [intFinSum, f7Add]
  | n + 1, a => by
    rw [Nat.pow_succ 7 n, Nat.mul_comm, intFinSum_base7_split, intFinSum_base7_split]
    have hstep : ∀ r, r < 7 → intFinSum (fun q => f (f7Add (n + 1) (r + 7 * q) a)) (7 ^ n) =
        intFinSum (fun q => f ((r + a % 7) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 7 ^ n →
          f7Add (n + 1) (r + 7 * q) a = (r + a % 7) % 7 + 7 * f7Add n q (a / 7) := by
        intro q _
        simp only [f7Add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (7 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f7_translate (fun u => f ((r + a % 7) % 7 + 7 * u)) n (a / 7)
    rw [intFinSum_congr 7 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have h7 : ∀ c : Fin 7, intFinSum (fun r => g ((r + c.val) % 7)) 7 = intFinSum g 7 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp [intFinSum]; omega
    exact h7 ⟨a % 7, Nat.mod_lt a (by omega)⟩

structure Cyc7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int

def c7Zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
def c7Add (a b : Cyc7) : Cyc7 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6⟩
def c7Scale (k : Int) (a : Cyc7) : Cyc7 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4, k * a.c5, k * a.c6⟩
def c7Conj (a : Cyc7) : Cyc7 := ⟨a.c0, a.c6, a.c5, a.c4, a.c3, a.c2, a.c1⟩
def c7Mul (a b : Cyc7) : Cyc7 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 + a.c5 * b.c6 + a.c6 * b.c5,
   a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0 + a.c6 * b.c6,
   a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0⟩
def c7Trace (a : Cyc7) : Int := 6 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4 - a.c5 - a.c6
def gnorm7 (a : Cyc7) : Int := c7Trace (c7Mul a (c7Conj a))
def zeta7Pow (r : Nat) : Cyc7 :=
  match r % 7 with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 1⟩
def cyc7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => c7Zero
  | k + 1 => c7Add (cyc7FinSum f k) (f k)

theorem c7Add_zero_left (a : Cyc7) : c7Add c7Zero a = a := by
  cases a; simp [c7Add, c7Zero]

theorem c7Trace_add (a b : Cyc7) : c7Trace (c7Add a b) = c7Trace a + c7Trace b := by
  cases a; cases b; simp [c7Trace, c7Add]; omega

theorem c7Trace_zero : c7Trace c7Zero = 0 := rfl

theorem c7Trace_scale (k : Int) (a : Cyc7) : c7Trace (c7Scale k a) = k * c7Trace a := by
  cases a with
  | mk a0 a1 a2 a3 a4 a5 a6 =>
    simp only [c7Trace, c7Scale, Int.mul_sub, ← Int.mul_assoc]
    rw [Int.mul_comm k 6]

theorem c7Conj_add (a b : Cyc7) : c7Conj (c7Add a b) = c7Add (c7Conj a) (c7Conj b) := by
  cases a; cases b; simp [c7Conj, c7Add]

theorem c7Conj_zero : c7Conj c7Zero = c7Zero := rfl

theorem c7Conj_scale (k : Int) (a : Cyc7) : c7Conj (c7Scale k a) = c7Scale k (c7Conj a) := by
  cases a; simp [c7Conj, c7Scale]

theorem c7Conj_mul (a b : Cyc7) : c7Conj (c7Mul a b) = c7Mul (c7Conj a) (c7Conj b) := by
  cases a; cases b
  simp only [c7Conj, c7Mul, Cyc7.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem c7Mul_add_left (a b c : Cyc7) : c7Mul a (c7Add b c) = c7Add (c7Mul a b) (c7Mul a c) := by
  cases a; cases b; cases c
  simp only [c7Mul, c7Add, Cyc7.mk.injEq, Int.mul_add]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem c7Mul_add_right (a b c : Cyc7) : c7Mul (c7Add a b) c = c7Add (c7Mul a c) (c7Mul b c) := by
  cases a; cases b; cases c
  simp only [c7Mul, c7Add, Cyc7.mk.injEq, Int.add_mul]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem c7Mul_zero_left (a : Cyc7) : c7Mul c7Zero a = c7Zero := by
  cases a; simp [c7Mul, c7Zero]

theorem c7Mul_zero_right (a : Cyc7) : c7Mul a c7Zero = c7Zero := by
  cases a; simp [c7Mul, c7Zero]

theorem c7Mul_comm (a b : Cyc7) : c7Mul a b = c7Mul b a := by
  cases a with
  | mk a0 a1 a2 a3 a4 a5 a6 =>
    cases b with
    | mk b0 b1 b2 b3 b4 b5 b6 =>
      simp only [c7Mul, Cyc7.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega
      · rw [Int.mul_comm b0, Int.mul_comm b1, Int.mul_comm b2, Int.mul_comm b3, Int.mul_comm b4, Int.mul_comm b5, Int.mul_comm b6]; omega

theorem c7Mul_assoc (a b c : Cyc7) : c7Mul (c7Mul a b) c = c7Mul a (c7Mul b c) := by
  cases a; cases b; cases c
  simp only [c7Mul, Cyc7.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem c7Mul_scale_left (k : Int) (a b : Cyc7) : c7Mul (c7Scale k a) b = c7Scale k (c7Mul a b) := by
  cases a; cases b
  simp only [c7Mul, c7Scale, Int.mul_add, Int.mul_assoc]

theorem c7Mul_scale_right (k : Int) (a b : Cyc7) : c7Mul a (c7Scale k b) = c7Scale k (c7Mul a b) := by
  cases a; cases b
  simp only [c7Mul, c7Scale, Int.mul_add, Int.mul_left_comm]

def c7Shift (a : Cyc7) : Cyc7 := ⟨a.c6, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5⟩

theorem c7Mul_zeta1_eq_shift (u : Cyc7) : c7Mul (zeta7Pow 1) u = c7Shift u := by
  cases u; simp [c7Mul, zeta7Pow, c7Shift]

theorem gnorm7_shift (u : Cyc7) : gnorm7 (c7Shift u) = gnorm7 u := by
  cases u with
  | mk a0 a1 a2 a3 a4 a5 a6 =>
    have hmul : c7Mul (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩) (c7Conj (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩)) =
                c7Mul ⟨a0, a1, a2, a3, a4, a5, a6⟩ (c7Conj ⟨a0, a1, a2, a3, a4, a5, a6⟩) := by
      simp only [c7Shift, c7Conj, c7Mul, Cyc7.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    unfold gnorm7
    rw [hmul]

theorem gnorm7_mul_zeta7 (r : Nat) (u : Cyc7) : gnorm7 (c7Mul (zeta7Pow r) u) = gnorm7 u := by
  have hzmod : zeta7Pow r = zeta7Pow (r % 7) := by
    unfold zeta7Pow
    rw [Nat.mod_mod]
  rw [hzmod]
  have hr := Nat.mod_lt r (by omega : 0 < 7)
  cases u with
  | mk a0 a1 a2 a3 a4 a5 a6 =>
    match r % 7, hr with
    | 0, _ => simp [zeta7Pow, c7Mul]
    | 1, _ =>
      have h1 : c7Mul (zeta7Pow 1) ⟨a0, a1, a2, a3, a4, a5, a6⟩ = c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩ := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h1, gnorm7_shift]
    | 2, _ =>
      have h2 : c7Mul (zeta7Pow 2) ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
                c7Shift (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩) := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h2, gnorm7_shift, gnorm7_shift]
    | 3, _ =>
      have h3 : c7Mul (zeta7Pow 3) ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
                c7Shift (c7Shift (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩)) := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h3, gnorm7_shift, gnorm7_shift, gnorm7_shift]
    | 4, _ =>
      have h4 : c7Mul (zeta7Pow 4) ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
                c7Shift (c7Shift (c7Shift (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩))) := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h4, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift]
    | 5, _ =>
      have h5 : c7Mul (zeta7Pow 5) ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
                c7Shift (c7Shift (c7Shift (c7Shift (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩)))) := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h5, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift]
    | 6, _ =>
      have h6 : c7Mul (zeta7Pow 6) ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
                c7Shift (c7Shift (c7Shift (c7Shift (c7Shift (c7Shift ⟨a0, a1, a2, a3, a4, a5, a6⟩))))) := by
        simp [zeta7Pow, c7Mul, c7Shift]
      rw [h6, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift, gnorm7_shift]
    | _ + 7, hr' => omega

/-- **MAIN THEOREM 1 (EXACT 15-SQUARE `Z[ζ_7]` SOS IDENTITY `c7Trace u ^ 2 <= 6 * gnorm7 u`)**! -/
theorem cyc7_trace_sq_le_6_gnorm7 (u : Cyc7) : c7Trace u * c7Trace u <= 6 * gnorm7 u := by
  cases u with
  | mk a0 a1 a2 a3 a4 a5 a6 =>
    let d1 := a0 - a1
    let d2 := a0 - a2
    let d3 := a0 - a3
    let d4 := a0 - a4
    let d5 := a0 - a5
    let d6 := a0 - a6
    have hid : 6 * gnorm7 ⟨a0, a1, a2, a3, a4, a5, a6⟩ -
        c7Trace ⟨a0, a1, a2, a3, a4, a5, a6⟩ * c7Trace ⟨a0, a1, a2, a3, a4, a5, a6⟩ =
        7 * ((d1 - d2) * (d1 - d2) + (d1 - d3) * (d1 - d3) + (d1 - d4) * (d1 - d4) +
             (d1 - d5) * (d1 - d5) + (d1 - d6) * (d1 - d6) +
             (d2 - d3) * (d2 - d3) + (d2 - d4) * (d2 - d4) + (d2 - d5) * (d2 - d5) +
             (d2 - d6) * (d2 - d6) +
             (d3 - d4) * (d3 - d4) + (d3 - d5) * (d3 - d5) + (d3 - d6) * (d3 - d6) +
             (d4 - d5) * (d4 - d5) + (d4 - d6) * (d4 - d6) + (d5 - d6) * (d5 - d6)) := by
      have m6 : ∀ x y : Int, x * (6 * y) = 6 * (x * y) := fun x y => by
        rw [← Int.mul_assoc, Int.mul_comm x 6, Int.mul_assoc]
      simp only [d1, d2, d3, d4, d5, d6, gnorm7, c7Trace, c7Mul, c7Conj,
                 Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, m6]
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
      have c50 : a5 * a0 = a0 * a5 := Int.mul_comm a5 a0
      have c51 : a5 * a1 = a1 * a5 := Int.mul_comm a5 a1
      have c52 : a5 * a2 = a2 * a5 := Int.mul_comm a5 a2
      have c53 : a5 * a3 = a3 * a5 := Int.mul_comm a5 a3
      have c54 : a5 * a4 = a4 * a5 := Int.mul_comm a5 a4
      have c60 : a6 * a0 = a0 * a6 := Int.mul_comm a6 a0
      have c61 : a6 * a1 = a1 * a6 := Int.mul_comm a6 a1
      have c62 : a6 * a2 = a2 * a6 := Int.mul_comm a6 a2
      have c63 : a6 * a3 = a3 * a6 := Int.mul_comm a6 a3
      have c64 : a6 * a4 = a4 * a6 := Int.mul_comm a6 a4
      have c65 : a6 * a5 = a5 * a6 := Int.mul_comm a6 a5
      rw [c10, c20, c21, c30, c31, c32, c40, c41, c42, c43,
          c50, c51, c52, c53, c54, c60, c61, c62, c63, c64, c65]
      omega
    have h12 := int_sq_nonneg (d1 - d2)
    have h13 := int_sq_nonneg (d1 - d3)
    have h14 := int_sq_nonneg (d1 - d4)
    have h15 := int_sq_nonneg (d1 - d5)
    have h16 := int_sq_nonneg (d1 - d6)
    have h23 := int_sq_nonneg (d2 - d3)
    have h24 := int_sq_nonneg (d2 - d4)
    have h25 := int_sq_nonneg (d2 - d5)
    have h26 := int_sq_nonneg (d2 - d6)
    have h34 := int_sq_nonneg (d3 - d4)
    have h35 := int_sq_nonneg (d3 - d5)
    have h36 := int_sq_nonneg (d3 - d6)
    have h45 := int_sq_nonneg (d4 - d5)
    have h46 := int_sq_nonneg (d4 - d6)
    have h56 := int_sq_nonneg (d5 - d6)
    omega

theorem zero_abs_zeta7_trace_amgm (x y : Int) (r : Nat) :
    x * y * c7Trace (zeta7Pow r) <= 3 * (x * x + y * y) := by
  unfold zeta7Pow
  have hr := Nat.mod_lt r (by omega : 0 < 7)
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
  match r % 7, hr with
  | 0, _ => simp only [c7Trace]; omega
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp only [c7Trace]; omega
  | _ + 7, hr' => omega

theorem zeta7Pow_mul (a b : Nat) : c7Mul (zeta7Pow a) (zeta7Pow b) = zeta7Pow (a + b) := by
  unfold zeta7Pow
  have ha := Nat.mod_lt a (by omega : 0 < 7)
  have hb := Nat.mod_lt b (by omega : 0 < 7)
  rw [Nat.add_mod a b 7]
  match a % 7, ha, b % 7, hb with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ => rfl
  | _ + 7, ha', _, _ => omega
  | _, _, _ + 7, hb' => omega

theorem c7Conj_zeta7Pow (a : Nat) : c7Conj (zeta7Pow a) = zeta7Pow (7 - a % 7) := by
  unfold zeta7Pow
  have ha := Nat.mod_lt a (by omega : 0 < 7)
  match a % 7, ha with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | _ + 7, ha' => omega

theorem zeta7Pow_dot_neg (n g x : Nat) :
    c7Conj (zeta7Pow (f7Dot n g x)) = zeta7Pow (f7Dot n (f7Neg n g) x) := by
  rw [c7Conj_zeta7Pow]
  unfold zeta7Pow
  have h0 := f7Dot_neg_left n g x
  have hlt1 : f7Dot n (f7Neg n g) x < 7 := by
    cases n with
    | zero => simp [f7Dot]
    | succ q => unfold f7Dot; exact Nat.mod_lt _ (by omega)
  have hlt2 : f7Dot n g x < 7 := by
    cases n with
    | zero => simp [f7Dot]
    | succ q => unfold f7Dot; exact Nat.mod_lt _ (by omega)
  have heq : (7 - f7Dot n g x % 7) % 7 = f7Dot n (f7Neg n g) x % 7 := by
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    omega
  rw [heq]

theorem cyc7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → cyc7FinSum f k = cyc7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cyc7FinSum]
    rw [cyc7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cyc7FinSum_add (f g : Nat → Cyc7) :
    ∀ k, cyc7FinSum (fun i => c7Add (f i) (g i)) k = c7Add (cyc7FinSum f k) (cyc7FinSum g k)
  | 0 => by simp [cyc7FinSum, c7Add_zero_left]
  | k + 1 => by
    simp only [cyc7FinSum]
    rw [cyc7FinSum_add f g k]
    cases cyc7FinSum f k
    cases cyc7FinSum g k
    cases f k
    cases g k
    simp only [c7Add, Cyc7.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cyc7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, cyc7FinSum (fun i => c7Mul c (f i)) k = c7Mul c (cyc7FinSum f k)
  | 0 => by simp [cyc7FinSum, c7Mul_zero_right]
  | k + 1 => by
    simp only [cyc7FinSum]
    rw [cyc7FinSum_mul_left c f k, c7Mul_add_left]

theorem cyc7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, cyc7FinSum (fun i => c7Mul (f i) c) k = c7Mul (cyc7FinSum f k) c
  | 0 => by simp [cyc7FinSum, c7Mul_zero_left]
  | k + 1 => by
    simp only [cyc7FinSum]
    rw [cyc7FinSum_mul_right c f k, c7Mul_add_right]

theorem cyc7FinSum_conj (f : Nat → Cyc7) :
    ∀ k, c7Conj (cyc7FinSum f k) = cyc7FinSum (fun i => c7Conj (f i)) k
  | 0 => by simp [cyc7FinSum, c7Conj_zero]
  | k + 1 => by
    simp only [cyc7FinSum]
    rw [c7Conj_add, cyc7FinSum_conj f k]

theorem cyc7FinSum_trace (f : Nat → Cyc7) :
    ∀ k, c7Trace (cyc7FinSum f k) = intFinSum (fun i => c7Trace (f i)) k
  | 0 => by simp [cyc7FinSum, intFinSum, c7Trace_zero]
  | k + 1 => by
    simp only [cyc7FinSum, intFinSum]
    rw [c7Trace_add, cyc7FinSum_trace f k]

theorem cyc7FinSum_base7_split (f : Nat → Cyc7) :
    ∀ m, cyc7FinSum f (7 * m) = cyc7FinSum (fun r => cyc7FinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [cyc7FinSum, c7Add_zero_left]
  | m + 1 => by
    have hs : ∀ k, cyc7FinSum f (7 * m + k) =
        c7Add (cyc7FinSum f (7 * m)) (cyc7FinSum (fun r => f (r + 7 * m)) k) := by
      intro k
      induction k with
      | zero =>
        cases cyc7FinSum f (7 * m)
        simp [cyc7FinSum, c7Add, c7Zero]
      | succ r ihr =>
        have he : 7 * m + (r + 1) = (7 * m + r) + 1 := by omega
        rw [he]
        simp only [cyc7FinSum]
        rw [ihr, Nat.add_comm r (7 * m)]
        cases cyc7FinSum f (7 * m)
        cases cyc7FinSum (fun r => f (r + 7 * m)) r
        cases f (7 * m + r)
        simp only [c7Add, Cyc7.mk.injEq]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [Nat.mul_succ, hs 7, cyc7FinSum_base7_split f m, ← cyc7FinSum_add]
    apply cyc7FinSum_congr 7
    intro r _
    simp [cyc7FinSum]

theorem f7_char_orthog_trace (u : Cyc7) :
    ∀ n a, a < 7 ^ n →
      c7Trace (c7Mul u (cyc7FinSum (fun x => zeta7Pow (f7Dot n a x)) (7 ^ n))) =
      if a = 0 then ((7 ^ n : Nat) : Int) * c7Trace u else 0
  | 0, a, ha => by
    simp only [Nat.pow_zero] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.pow_zero, ite_true, Int.natCast_one, Int.one_mul, cyc7FinSum, f7Dot, zeta7Pow, c7Add_zero_left]
    cases u
    simp [c7Mul, c7Trace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 7 n, Nat.mul_comm, cyc7FinSum_base7_split]
    have hfact : ∀ r, r < 7 →
        cyc7FinSum (fun q => zeta7Pow (f7Dot (n + 1) a (r + 7 * q))) (7 ^ n) =
        c7Mul (zeta7Pow ((a % 7) * r)) (cyc7FinSum (fun q => zeta7Pow (f7Dot n (a / 7) q)) (7 ^ n)) := by
      intro r hr
      rw [← cyc7FinSum_mul_left]
      apply cyc7FinSum_congr (7 ^ n)
      intro q _
      simp only [f7Dot]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, zeta7Pow_mul]
      unfold zeta7Pow
      rw [Nat.mod_mod]
    rw [cyc7FinSum_congr 7 hfact, cyc7FinSum_mul_right, ← c7Mul_assoc]
    have ha_div : a / 7 < 7 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f7_char_orthog_trace (c7Mul u (cyc7FinSum (fun r => zeta7Pow ((a % 7) * r)) 7)) n (a / 7) ha_div
    rw [ih]
    have hsum1d : ∀ d : Fin 7, cyc7FinSum (fun r => zeta7Pow (d.val * r)) 7 =
        if d.val = 0 then ⟨7, 0, 0, 0, 0, 0, 0⟩ else ⟨1, 1, 1, 1, 1, 1, 1⟩ := by
      intro d
      match d with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
        simp [cyc7FinSum, zeta7Pow, c7Add, c7Zero]
    have h1d : ∀ d : Fin 7,
        c7Trace (c7Mul u (cyc7FinSum (fun r => zeta7Pow (d.val * r)) 7)) =
        if d.val = 0 then 7 * c7Trace u else 0 := by
      intro d
      rw [hsum1d d]
      by_cases hd : d.val = 0
      · simp only [hd, ite_true]
        cases u
        simp only [c7Mul, c7Trace]
        omega
      · simp only [hd, ite_false]
        cases u
        simp only [c7Mul, c7Trace]
        omega
    have h1d' := h1d ⟨a % 7, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 7
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢
      rw [h1d']
      rw [Int.natCast_mul]
      change ((7 ^ n : Nat) : Int) * (7 * c7Trace u) = (7 : Int) * ((7 ^ n : Nat) : Int) * c7Trace u
      rw [← Int.mul_assoc, Int.mul_comm ((7 ^ n : Nat) : Int) 7]
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 7 = 0
      · have hm_nz : a % 7 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-! ### Part 2: THEOREMS 2, 3 & 4 — `F_7^n` SKEW-SYMMETRY ANNIHILATION (`CONST 36`) & CHAR-7 QUAD INTEGRATION! -/

def dft7 (n : Nat) (F : Nat → Int) (g : Nat) : Cyc7 :=
  cyc7FinSum (fun x => c7Scale (F x) (zeta7Pow (f7Dot n g x))) (7 ^ n)

def W_two7 (n : Nat) (f1 f2 : Nat → Int) (h g : Nat) : Int :=
  gnorm7 (dft7 n (fun x => f1 x * f2 (f7Add n x h)) g)

def W_spec7 (n : Nat) (f : Nat → Int) (h g : Nat) : Int := W_two7 n f f h g

def L2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (7 ^ n)

def kerSkew7 (n : Nat) (M MT : Nat → Nat) : Int :=
  intFinSum (fun k => if f7Sub n (M k) (MT k) = 0 then 1 else 0) (7 ^ n)

/-- **MAIN THEOREM 2 (EXACT CONSTANT-1 `F_7^n` TWO-FUNCTION SKEW-SYMMETRY ANNIHILATION OVER `Z[ζ_7]`)**:
    For EVERY `n : Nat`, ANY TWO functions `f1, f2 : F_7^n → Int`, ANY additive linear map `M` with adjoint `MT`,
    and EVERY frequency shift `g0 < 7^n`:
      **`(∑_{h < 7^n} W_two7 n f1 f2 h (f7Add n (M h) g0))^2 <= 36 * 7^n * kerSkew7 n M MT * (L2(f1)^2 * L2(f2)^2)`**! -/
theorem m04_f7n_two_func_skew_annihilation_cyc7 (n : Nat) (f1 f2 : Nat → Int) (M MT : Nat → Nat)
    (g0 : Nat) (hg0 : g0 < 7 ^ n)
    (hM_lt : ∀ x, x < 7 ^ n → M x < 7 ^ n) (hMT_lt : ∀ x, x < 7 ^ n → MT x < 7 ^ n)
    (hM_add : ∀ x y, x < 7 ^ n → y < 7 ^ n → M (f7Add n x y) = f7Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 7 ^ n → y < 7 ^ n → MT (f7Add n x y) = f7Add n (MT x) (MT y))
    (hadj : ∀ h b, h < 7 ^ n → b < 7 ^ n → f7Dot n (M h) b = f7Dot n h (MT b)) :
    let Phi := intFinSum (fun h => W_two7 n f1 f2 h (f7Add n (M h) g0)) (7 ^ n)
    let L1 := L2_f7 n f1
    let L2 := L2_f7 n f2
    Phi * Phi <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * ((L1 * L1) * (L2 * L2)) := by
  let _ := hg0
  intro Phi L1 L2
  have hM_neg : ∀ x, x < 7 ^ n → M (f7Neg n x) = f7Neg n (M x) := by
    intro x hx
    have h0 : M 0 = 0 := by
      have h1 := hM_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      rw [f7Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
      have h2 := congrArg (fun u => f7Sub n u (M 0)) h1
      rw [f7Add_sub_cancel n (M 0) (M 0) (hM_lt 0 (Nat.pow_pos (by omega))), f7Sub, f7Add_neg_self] at h2
      exact h2.symm
    have h1 := hM_add x (f7Neg n x) hx (f7Neg_lt n x)
    rw [f7Add_neg_self, h0] at h1
    have h2 : f7Add n (f7Neg n (M x)) (f7Add n (M x) (M (f7Neg n x))) = f7Neg n (M x) := by
      rw [← h1, f7Add_zero_right n _ (f7Neg_lt n _)]
    rw [← f7Add_assoc, f7Add_comm n (f7Neg n (M x)), f7Add_neg_self, f7Add_comm,
        f7Add_zero_right n _ (hM_lt _ (f7Neg_lt n x))] at h2
    exact h2
  have hMT_neg : ∀ x, x < 7 ^ n → MT (f7Neg n x) = f7Neg n (MT x) := by
    intro x hx
    have h0 : MT 0 = 0 := by
      have h1 := hMT_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      rw [f7Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
      have h2 := congrArg (fun u => f7Sub n u (MT 0)) h1
      rw [f7Add_sub_cancel n (MT 0) (MT 0) (hMT_lt 0 (Nat.pow_pos (by omega))), f7Sub, f7Add_neg_self] at h2
      exact h2.symm
    have h1 := hMT_add x (f7Neg n x) hx (f7Neg_lt n x)
    rw [f7Add_neg_self, h0] at h1
    have h2 : f7Add n (f7Neg n (MT x)) (f7Add n (MT x) (MT (f7Neg n x))) = f7Neg n (MT x) := by
      rw [← h1, f7Add_zero_right n _ (f7Neg_lt n _)]
    rw [← f7Add_assoc, f7Add_comm n (f7Neg n (MT x)), f7Add_neg_self, f7Add_comm,
        f7Add_zero_right n _ (hMT_lt _ (f7Neg_lt n x))] at h2
    exact h2
  let U : Nat → Nat → Cyc7 := fun a b =>
    cyc7FinSum (fun d => c7Scale (f1 d * f2 (f7Sub n (f7Add n a b) d))
      (zeta7Pow ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) + f7Dot n (f7Neg n (f7Add n (M b) (MT a))) d))) (7 ^ n)
  let Z : Nat → Nat → Cyc7 := fun a b => c7Mul (zeta7Pow (f7Dot n (M b) a + f7Dot n g0 a)) (U a b)
  have hPhi_eq : Phi = intFinSum (fun a => intFinSum (fun b => (f1 a * f2 b) * c7Trace (Z a b)) (7 ^ n)) (7 ^ n) := by
    unfold Phi W_two7 gnorm7 dft7
    have h1 : ∀ h, h < 7 ^ n →
        c7Trace (c7Mul (cyc7FinSum (fun x => c7Scale (f1 x * f2 (f7Add n x h)) (zeta7Pow (f7Dot n (f7Add n (M h) g0) x))) (7 ^ n))
                       (c7Conj (cyc7FinSum (fun x => c7Scale (f1 x * f2 (f7Add n x h)) (zeta7Pow (f7Dot n (f7Add n (M h) g0) x))) (7 ^ n)))) =
        intFinSum (fun a => intFinSum (fun d =>
          (f1 a * f2 (f7Add n d h)) * (f1 d * f2 (f7Add n a h)) *
          c7Trace (zeta7Pow (f7Dot n (f7Add n (M h) g0) (f7Sub n a d)))) (7 ^ n)) (7 ^ n) := by
      intro h _
      rw [cyc7FinSum_conj, ← cyc7FinSum_mul_right, cyc7FinSum_trace]
      apply intFinSum_congr (7 ^ n)
      intro a _
      rw [← cyc7FinSum_mul_left, cyc7FinSum_trace]
      apply intFinSum_congr (7 ^ n)
      intro d _
      rw [c7Conj_scale, c7Mul_scale_left, c7Mul_scale_right, c7Trace_scale, c7Trace_scale]
      have hz : c7Mul (zeta7Pow (f7Dot n (f7Add n (M h) g0) a)) (c7Conj (zeta7Pow (f7Dot n (f7Add n (M h) g0) d))) =
                zeta7Pow (f7Dot n (f7Add n (M h) g0) (f7Sub n a d)) := by
        rw [zeta7Pow_dot_neg, zeta7Pow_mul]
        unfold zeta7Pow
        rw [f7Dot_neg_swap, ← f7Dot_add_right]
        unfold f7Sub
        have hlt_d : f7Dot n (f7Add n (M h) g0) (f7Add n a (f7Neg n d)) < 7 := by
          cases n with
          | zero => simp [f7Dot]
          | succ q => unfold f7Dot; exact Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hlt_d]
      rw [hz]
      have hsc : (f1 a * f2 (f7Add n a h)) * ((f1 d * f2 (f7Add n d h)) *
                 c7Trace (zeta7Pow (f7Dot n (f7Add n (M h) g0) (f7Sub n a d)))) =
                 (f1 a * f2 (f7Add n d h)) * (f1 d * f2 (f7Add n a h)) *
                 c7Trace (zeta7Pow (f7Dot n (f7Add n (M h) g0) (f7Sub n a d))) := by
        rw [← Int.mul_assoc]
        congr 1
        have hperm : ∀ w x y z : Int, (w * x) * (y * z) = (w * z) * (y * x) := fun w x y z => by grind
        exact hperm _ _ _ _
      exact hsc
    rw [intFinSum_congr (7 ^ n) h1, intFinSum_swap]
    apply intFinSum_congr (7 ^ n)
    intro a ha
    rw [intFinSum_swap]
    have hd_tr : ∀ d, d < 7 ^ n →
        intFinSum (fun h => (f1 a * f2 (f7Add n d h)) * (f1 d * f2 (f7Add n a h)) *
          c7Trace (zeta7Pow (f7Dot n (f7Add n (M h) g0) (f7Sub n a d)))) (7 ^ n) =
        intFinSum (fun b => (f1 a * f2 b) * (f1 d * f2 (f7Sub n (f7Add n a b) d)) *
          c7Trace (c7Mul (zeta7Pow (f7Dot n (M b) a + f7Dot n g0 a))
                         (zeta7Pow ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) + f7Dot n (f7Neg n (f7Add n (M b) (MT a))) d)))) (7 ^ n) := by
      intro d hd
      rw [← intFinSum_f7_translate (fun b => (f1 a * f2 b) * (f1 d * f2 (f7Sub n (f7Add n a b) d)) *
        c7Trace (c7Mul (zeta7Pow (f7Dot n (M b) a + f7Dot n g0 a))
                       (zeta7Pow ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) + f7Dot n (f7Neg n (f7Add n (M b) (MT a))) d)))) n d]
      apply intFinSum_congr (7 ^ n)
      intro h hh
      have eah : f7Sub n (f7Add n a (f7Add n h d)) d = f7Add n a h := by
        unfold f7Sub
        rw [← f7Add_assoc n a h d, f7Add_assoc, f7Add_neg_self, f7Add_zero_right n _ (f7Add_lt n a h)]
      have eb : f7Add n h d = f7Add n d h := f7Add_comm n h d
      rw [eah, eb]
      congr 1
      congr 1
      rw [zeta7Pow_mul]
      unfold zeta7Pow
      have hphase : f7Dot n (f7Add n (M h) g0) (f7Sub n a d) % 7 =
          ((f7Dot n (M (f7Add n d h)) a + f7Dot n g0 a) +
           ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) +
            f7Dot n (f7Neg n (f7Add n (M (f7Add n d h)) (MT a))) d)) % 7 := by
        have hlt_dot : f7Dot n (f7Add n (M h) g0) (f7Sub n a d) < 7 := by
          cases n with
          | zero => simp [f7Dot]
          | succ q => unfold f7Dot; exact Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hlt_dot, f7Dot_add_left, hM_add d h hd hh]
        have hL1 : f7Dot n (M h) (f7Sub n a d) = (f7Dot n (M h) a + f7Dot n (f7Neg n (M h)) d) % 7 := by
          unfold f7Sub; rw [f7Dot_add_right, f7Dot_neg_swap]
        have hL2 : f7Dot n g0 (f7Sub n a d) = (f7Dot n g0 a + f7Dot n (f7Neg n g0) d) % 7 := by
          unfold f7Sub; rw [f7Dot_add_right, f7Dot_neg_swap]
        have hR1 : f7Dot n (f7Add n (M d) (M h)) a = (f7Dot n (M d) a + f7Dot n (M h) a) % 7 :=
          f7Dot_add_left n _ _ a
        have hR2 : f7Dot n (f7Neg n (f7Add n (f7Add n (M d) (M h)) (MT a))) d =
                   (f7Dot n (f7Neg n (M d)) d + f7Dot n (f7Neg n (M h)) d + f7Dot n (f7Neg n (MT a)) d) % 7 := by
          rw [f7Neg_add n _ _ (f7Add_lt n _ _) (hMT_lt a ha), f7Neg_add n _ _ (hM_lt d hd) (hM_lt h hh),
              f7Dot_add_left, f7Dot_add_left, Nat.add_mod (_ % 7), Nat.mod_mod, ← Nat.add_mod]
        have hcancel1 : (f7Dot n (M d) d + f7Dot n (f7Neg n (M d)) d) % 7 = 0 := by
          rw [Nat.add_comm]; exact f7Dot_neg_left n (M d) d
        have hcancel2 : (f7Dot n (M d) a + f7Dot n (f7Neg n (MT a)) d) % 7 = 0 := by
          rw [hadj d a hd ha, f7Dot_comm n d (MT a), Nat.add_comm]
          exact f7Dot_neg_left n (MT a) d
        rw [hL1, hL2, hR1, hR2]
        omega
      rw [hphase]
    rw [intFinSum_congr (7 ^ n) hd_tr, intFinSum_swap]
    apply intFinSum_congr (7 ^ n)
    intro b _
    have hterm : ∀ d, d < 7 ^ n →
        (f1 a * f2 b) * (f1 d * f2 (f7Sub n (f7Add n a b) d)) *
        c7Trace (c7Mul (zeta7Pow (f7Dot n (M b) a + f7Dot n g0 a))
                       (zeta7Pow ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) + f7Dot n (f7Neg n (f7Add n (M b) (MT a))) d))) =
        (f1 a * f2 b) *
        c7Trace (c7Mul (zeta7Pow (f7Dot n (M b) a + f7Dot n g0 a))
                       (c7Scale (f1 d * f2 (f7Sub n (f7Add n a b) d))
                         (zeta7Pow ((f7Dot n (M d) d + f7Dot n (f7Neg n g0) d) + f7Dot n (f7Neg n (f7Add n (M b) (MT a))) d)))) := by
      intro d _
      rw [c7Mul_scale_right, c7Trace_scale, Int.mul_assoc]
    rw [intFinSum_congr (7 ^ n) hterm, intFinSum_mul_left]
    congr 1
    unfold Z U
    rw [← cyc7FinSum_mul_left, cyc7FinSum_trace]
  have hStep1 : Phi * Phi <= 6 * (L1 * L2) * intFinSum (fun a => intFinSum (fun b => gnorm7 (U a b)) (7 ^ n)) (7 ^ n) := by
    rw [hPhi_eq]
    have hcs := int_cs_2d (fun a b => f1 a * f2 b) (fun a b => c7Trace (Z a b)) (7 ^ n) (7 ^ n)
    have hff : intFinSum (fun a => intFinSum (fun b => (f1 a * f2 b) * (f1 a * f2 b)) (7 ^ n)) (7 ^ n) = L1 * L2 := by
      unfold L1 L2 L2_f7
      have hsq4 : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by grind
      rw [intFinSum_congr (7 ^ n) (fun a _ => by
            rw [intFinSum_congr (7 ^ n) (fun b _ => hsq4 (f1 a) (f2 b)), intFinSum_mul_left]),
          intFinSum_mul_right]
    rw [hff] at hcs
    have htr6 : intFinSum (fun a => intFinSum (fun b => c7Trace (Z a b) * c7Trace (Z a b)) (7 ^ n)) (7 ^ n) <=
                6 * intFinSum (fun a => intFinSum (fun b => gnorm7 (U a b)) (7 ^ n)) (7 ^ n) := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (7 ^ n)
      intro a _
      rw [← intFinSum_mul_left]
      apply intFinSum_mono (7 ^ n)
      intro b _
      have h1 := cyc7_trace_sq_le_6_gnorm7 (Z a b)
      unfold Z at h1
      rw [gnorm7_mul_zeta7] at h1
      exact h1
    have hL1L2_nn : 0 <= L1 * L2 :=
      Int.mul_nonneg (intFinSum_nonneg (7 ^ n) (fun _ _ => int_sq_nonneg _))
                     (intFinSum_nonneg (7 ^ n) (fun _ _ => int_sq_nonneg _))
    have hm := Int.mul_le_mul_of_nonneg_left htr6 hL1L2_nn
    have hre : L1 * L2 * (6 * intFinSum (fun a => intFinSum (fun b => gnorm7 (U a b)) (7 ^ n)) (7 ^ n)) =
               6 * (L1 * L2) * intFinSum (fun a => intFinSum (fun b => gnorm7 (U a b)) (7 ^ n)) (7 ^ n) := by
      rw [← Int.mul_assoc, Int.mul_comm (L1 * L2) 6]
    rw [hre] at hm
    exact Int.le_trans hcs hm
  have hStep2 : intFinSum (fun a => intFinSum (fun b => gnorm7 (U a b)) (7 ^ n)) (7 ^ n) <=
                6 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * (L1 * L2) := by
    rw [intFinSum_swap]
    let qd : Nat → Nat := fun d => f7Dot n (M d) d + f7Dot n (f7Neg n g0) d
    have hb_tr : ∀ b, b < 7 ^ n →
        intFinSum (fun a => gnorm7 (U a b)) (7 ^ n) =
        intFinSum (fun s => intFinSum (fun d1 => intFinSum (fun d2 =>
          (f1 d1 * f2 (f7Sub n s d1)) * (f1 d2 * f2 (f7Sub n s d2)) *
          c7Trace (c7Mul (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (MT s)) d1))
                                (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (MT s)) d2))))
                         (zeta7Pow (f7Dot n (f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2))) b)))) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
      intro b hb
      rw [← intFinSum_f7_translate (fun a => gnorm7 (U a b)) n (f7Neg n b)]
      apply intFinSum_congr (7 ^ n)
      intro s hs
      have hab : f7Add n (f7Add n s (f7Neg n b)) b = s := f7Sub_add_cancel n s b hs
      unfold gnorm7 U
      rw [cyc7FinSum_conj, ← cyc7FinSum_mul_right, cyc7FinSum_trace]
      apply intFinSum_congr (7 ^ n)
      intro d1 hd1
      rw [← cyc7FinSum_mul_left, cyc7FinSum_trace]
      apply intFinSum_congr (7 ^ n)
      intro d2 hd2
      rw [hab, c7Conj_scale, c7Mul_scale_left, c7Mul_scale_right, c7Trace_scale, c7Trace_scale]
      have hz : c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (f7Add n (M b) (MT (f7Add n s (f7Neg n b))))) d1))
                      (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (f7Add n (M b) (MT (f7Add n s (f7Neg n b))))) d2))) =
                c7Mul (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (MT s)) d1))
                             (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (MT s)) d2))))
                      (zeta7Pow (f7Dot n (f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2))) b)) := by
        have hcz_mul : ∀ p q, c7Conj (zeta7Pow (p + q)) = c7Mul (c7Conj (zeta7Pow p)) (c7Conj (zeta7Pow q)) := fun p q => by
          rw [← zeta7Pow_mul, c7Conj_mul]
        have hlin : f7Add n (M b) (MT (f7Add n s (f7Neg n b))) = f7Add n (MT s) (f7Sub n (M b) (MT b)) := by
          rw [hMT_add s (f7Neg n b) hs (f7Neg_lt n b), hMT_neg b hb]
          unfold f7Sub
          rw [← f7Add_assoc, f7Add_comm n (M b) (MT s), f7Add_assoc]
        have hsub_lt : ∀ u v, f7Sub n u v < 7 ^ n := fun u v => f7Add_lt n u (f7Neg n v)
        rw [hlin, f7Neg_add n _ _ (hMT_lt s hs) (hsub_lt _ _)]
        rw [f7Dot_add_left n _ _ d1, f7Dot_add_left n _ _ d2]
        have hz_mod : ∀ p q, zeta7Pow (p + q % 7) = c7Mul (zeta7Pow p) (zeta7Pow q) := fun p q => by
          rw [zeta7Pow_mul]
          unfold zeta7Pow
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hz_mod _ (f7Dot n (f7Neg n (MT s)) d1 + _), hz_mod _ (f7Dot n (f7Neg n (MT s)) d2 + _)]
        rw [← zeta7Pow_mul (f7Dot n (f7Neg n (MT s)) d1), ← zeta7Pow_mul (f7Dot n (f7Neg n (MT s)) d2)]
        rw [c7Conj_mul, c7Conj_mul, ← zeta7Pow_mul (qd d1), hcz_mul (qd d2),
            ← c7Mul_assoc (zeta7Pow (qd d1)), ← c7Mul_assoc (c7Conj (zeta7Pow (qd d2)))]
        have h4 : ∀ p q r t : Cyc7, c7Mul (c7Mul p q) (c7Mul r t) = c7Mul (c7Mul p r) (c7Mul q t) := fun p q r t => by
          rw [c7Mul_assoc, ← c7Mul_assoc q r t, c7Mul_comm q r, c7Mul_assoc r q t, ← c7Mul_assoc]
        rw [h4]
        congr 1
        rw [zeta7Pow_dot_neg, zeta7Pow_mul]
        unfold zeta7Pow
        have h1' : (f7Dot n (f7Neg n (f7Sub n (M b) (MT b))) d1 +
                    f7Dot n (f7Neg n (f7Neg n (f7Sub n (M b) (MT b)))) d2) % 7 =
                   f7Dot n (f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2))) b % 7 := by
          rw [f7Neg_neg n _ (hsub_lt _ _)]
          have hskew_adj : ∀ x, x < 7 ^ n →
              f7Dot n (f7Sub n (M b) (MT b)) x = f7Dot n (f7Neg n (f7Sub n (M x) (MT x))) b := by
            intro x hx
            unfold f7Sub
            rw [f7Neg_add n _ _ (hM_lt x hx) (f7Neg_lt n (MT x)), f7Neg_neg n _ (hMT_lt x hx),
                f7Dot_add_left, f7Dot_add_left, f7Dot_neg_swap, f7Dot_neg_swap]
            rw [hadj b x hb hx, f7Dot_comm n b (MT x), f7Dot_comm n (MT b) (f7Neg n x), ← f7Dot_neg_swap,
                ← hadj (f7Neg n x) b (f7Neg_lt n x) hb, hM_neg x hx, f7Dot_neg_swap, Nat.add_comm]
          rw [f7Dot_neg_swap, hskew_adj (f7Neg n d1) (f7Neg_lt n d1), hskew_adj d2 hd2]
          rw [hM_neg d1 hd1, hMT_neg d1 hd1]
          have hsub_neg : f7Sub n (f7Neg n (M d1)) (f7Neg n (MT d1)) = f7Neg n (f7Sub n (M d1) (MT d1)) := by
            unfold f7Sub
            rw [f7Neg_add n _ _ (hM_lt d1 hd1) (f7Neg_lt n (MT d1))]
          rw [hsub_neg, f7Neg_neg n _ (hsub_lt _ _), ← f7Dot_add_left]
          have hlin2 : f7Add n (f7Sub n (M d1) (MT d1)) (f7Neg n (f7Sub n (M d2) (MT d2))) =
                       f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) := by
            unfold f7Sub
            rw [hM_add d1 (f7Neg n d2) hd1 (f7Neg_lt n d2), hMT_add d1 (f7Neg n d2) hd1 (f7Neg_lt n d2),
                hM_neg d2 hd2, hMT_neg d2 hd2,
                f7Neg_add n _ _ (hM_lt d2 hd2) (f7Neg_lt n (MT d2)),
                f7Neg_add n _ _ (hMT_lt d1 hd1) (f7Neg_lt n (MT d2))]
            rw [f7Add_assoc, ← f7Add_assoc n (f7Neg n (MT d1)) (f7Neg n (M d2)),
                f7Add_comm n (f7Neg n (MT d1)) (f7Neg n (M d2)),
                f7Add_assoc n (f7Neg n (M d2)) (f7Neg n (MT d1)), ← f7Add_assoc]
          have hlt_sub : f7Dot n (f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2))) b < 7 := by
            cases n with
            | zero => simp [f7Dot]
            | succ q => unfold f7Dot; exact Nat.mod_lt _ (by omega)
          rw [hlin2, Nat.mod_eq_of_lt hlt_sub]
        rw [h1']
      change (f1 d1 * f2 (f7Sub n s d1)) * ((f1 d2 * f2 (f7Sub n s d2)) *
             c7Trace (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (f7Add n (M b) (MT (f7Add n s (f7Neg n b))))) d1))
                            (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (f7Add n (M b) (MT (f7Add n s (f7Neg n b))))) d2))))) = _
      rw [hz, ← Int.mul_assoc]
    rw [intFinSum_congr (7 ^ n) hb_tr, intFinSum_swap]
    have hs_swap : ∀ s, s < 7 ^ n →
        intFinSum (fun b => intFinSum (fun d1 => intFinSum (fun d2 =>
          (f1 d1 * f2 (f7Sub n s d1)) * (f1 d2 * f2 (f7Sub n s d2)) *
          c7Trace (c7Mul (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (MT s)) d1))
                                (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (MT s)) d2))))
                         (zeta7Pow (f7Dot n (f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2))) b)))) (7 ^ n)) (7 ^ n)) (7 ^ n) =
        ((7 ^ n : Nat) : Int) * intFinSum (fun d1 => intFinSum (fun d2 =>
          if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
            (f1 d1 * f2 (f7Sub n s d1)) * (f1 d2 * f2 (f7Sub n s d2)) *
            c7Trace (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (MT s)) d1))
                           (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (MT s)) d2))))
          else 0) (7 ^ n)) (7 ^ n) := by
      intro s _
      rw [intFinSum_swap, ← intFinSum_mul_left]
      apply intFinSum_congr (7 ^ n)
      intro d1 _
      rw [intFinSum_swap, ← intFinSum_mul_left]
      apply intFinSum_congr (7 ^ n)
      intro d2 _
      have hsub_lt : ∀ u v, f7Sub n u v < 7 ^ n := fun u v => f7Add_lt n u (f7Neg n v)
      rw [intFinSum_mul_left, ← cyc7FinSum_trace, cyc7FinSum_mul_left, f7_char_orthog_trace _ n _ (hsub_lt _ _)]
      by_cases h0 : f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0
      · simp only [h0, ite_true]
        rw [← Int.mul_assoc, Int.mul_comm ((f1 d1 * f2 (f7Sub n s d1)) * (f1 d2 * f2 (f7Sub n s d2))) ((7 ^ n : Nat) : Int),
            Int.mul_assoc]
      · simp [h0]
    rw [intFinSum_congr (7 ^ n) hs_swap, intFinSum_mul_left]
    have hpt_le : ∀ s d1 d2, s < 7 ^ n → d1 < 7 ^ n → d2 < 7 ^ n →
        (if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
          (f1 d1 * f2 (f7Sub n s d1)) * (f1 d2 * f2 (f7Sub n s d2)) *
          c7Trace (c7Mul (zeta7Pow (qd d1 + f7Dot n (f7Neg n (MT s)) d1))
                         (c7Conj (zeta7Pow (qd d2 + f7Dot n (f7Neg n (MT s)) d2))))
         else 0) <=
        (if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
          3 * ((f1 d1 * f2 (f7Sub n s d1)) * (f1 d1 * f2 (f7Sub n s d1)) +
               (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))
         else 0) := by
      intro s d1 d2 _ _ _
      by_cases h0 : f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0
      · simp only [h0, ite_true]
        rw [c7Conj_zeta7Pow, zeta7Pow_mul]
        exact zero_abs_zeta7_trace_amgm _ _ _
      · simp [h0]
    have hmono := intFinSum_mono (7 ^ n) (fun s hs =>
      intFinSum_mono (7 ^ n) (fun d1 hd1 =>
        intFinSum_mono (7 ^ n) (fun d2 hd2 => hpt_le s d1 d2 hs hd1 hd2)))
    have heval : intFinSum (fun s => intFinSum (fun d1 => intFinSum (fun d2 =>
          if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
            3 * ((f1 d1 * f2 (f7Sub n s d1)) * (f1 d1 * f2 (f7Sub n s d1)) +
                 (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))
          else 0) (7 ^ n)) (7 ^ n)) (7 ^ n) =
        6 * kerSkew7 n M MT * (L1 * L2) := by
      have hsw_d : ∀ s, intFinSum (fun d1 => intFinSum (fun d2 =>
            if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
              3 * ((f1 d1 * f2 (f7Sub n s d1)) * (f1 d1 * f2 (f7Sub n s d1)) +
                   (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))
            else 0) (7 ^ n)) (7 ^ n) =
          intFinSum (fun k => (if f7Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
            intFinSum (fun d2 =>
              3 * ((f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) *
                   (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) +
                   (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))) (7 ^ n)) (7 ^ n) := by
        intro s
        rw [intFinSum_swap]
        have htr : ∀ d2, d2 < 7 ^ n →
            intFinSum (fun d1 =>
              if f7Sub n (M (f7Sub n d1 d2)) (MT (f7Sub n d1 d2)) = 0 then
                3 * ((f1 d1 * f2 (f7Sub n s d1)) * (f1 d1 * f2 (f7Sub n s d1)) +
                     (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))
              else 0) (7 ^ n) =
            intFinSum (fun k => (if f7Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
              (3 * ((f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) *
                    (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) +
                    (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2))))) (7 ^ n) := by
          intro d2 _
          rw [← intFinSum_f7_translate _ n d2]
          apply intFinSum_congr (7 ^ n)
          intro k hk
          rw [f7Add_sub_cancel n k d2 hk]
          by_cases h0 : f7Sub n (M k) (MT k) = 0 <;> simp [h0]
        rw [intFinSum_congr (7 ^ n) htr, intFinSum_swap]
        apply intFinSum_congr (7 ^ n)
        intro k _
        rw [intFinSum_mul_left]
      rw [intFinSum_congr (7 ^ n) (fun s _ => hsw_d s), intFinSum_swap]
      have hk_eval : ∀ k, k < 7 ^ n →
          intFinSum (fun s => (if f7Sub n (M k) (MT k) = 0 then (1 : Int) else 0) *
            intFinSum (fun d2 =>
              3 * ((f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) *
                   (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) +
                   (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))) (7 ^ n)) (7 ^ n) =
          (if f7Sub n (M k) (MT k) = 0 then (1 : Int) else 0) * (6 * (L1 * L2)) := by
        intro k _
        rw [intFinSum_mul_left]
        congr 1
        have hsq4 : ∀ x y : Int, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by grind
        have hd2_eval : ∀ d2, d2 < 7 ^ n →
            intFinSum (fun s =>
              3 * ((f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) *
                   (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) +
                   (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2)))) (7 ^ n) =
            3 * ((f1 (f7Add n k d2) * f1 (f7Add n k d2)) * L2 + (f1 d2 * f1 d2) * L2) := by
          intro d2 _
          rw [intFinSum_mul_left, intFinSum_add]
          have hs1 : intFinSum (fun s =>
              (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2))) *
              (f1 (f7Add n k d2) * f2 (f7Sub n s (f7Add n k d2)))) (7 ^ n) =
              (f1 (f7Add n k d2) * f1 (f7Add n k d2)) * L2 := by
            unfold L2 L2_f7
            rw [intFinSum_congr (7 ^ n) (fun s _ => hsq4 (f1 (f7Add n k d2)) (f2 (f7Sub n s (f7Add n k d2)))),
                intFinSum_mul_left]
            congr 1
            unfold f7Sub
            exact intFinSum_f7_translate (fun u => f2 u * f2 u) n _
          have hs2 : intFinSum (fun s =>
              (f1 d2 * f2 (f7Sub n s d2)) * (f1 d2 * f2 (f7Sub n s d2))) (7 ^ n) =
              (f1 d2 * f1 d2) * L2 := by
            unfold L2 L2_f7
            rw [intFinSum_congr (7 ^ n) (fun s _ => hsq4 (f1 d2) (f2 (f7Sub n s d2))),
                intFinSum_mul_left]
            congr 1
            unfold f7Sub
            exact intFinSum_f7_translate (fun u => f2 u * f2 u) n _
          rw [hs1, hs2]
        rw [intFinSum_swap, intFinSum_congr (7 ^ n) hd2_eval]
        rw [intFinSum_mul_left, intFinSum_add, intFinSum_mul_right, intFinSum_mul_right]
        have ht1 : intFinSum (fun d2 => f1 (f7Add n k d2) * f1 (f7Add n k d2)) (7 ^ n) = L1 := by
          rw [intFinSum_congr (7 ^ n) (fun d2 _ => by rw [f7Add_comm n k d2])]
          exact intFinSum_f7_translate (fun u => f1 u * f1 u) n k
        rw [ht1]
        have ht2 : intFinSum (fun d2 => f1 d2 * f1 d2) (7 ^ n) = L1 := rfl
        rw [ht2]
        omega
      rw [intFinSum_congr (7 ^ n) hk_eval, intFinSum_mul_right]
      change kerSkew7 n M MT * (6 * (L1 * L2)) = 6 * kerSkew7 n M MT * (L1 * L2)
      rw [← Int.mul_assoc, Int.mul_comm (kerSkew7 n M MT) 6]
    rw [heval] at hmono
    have hm := Int.mul_le_mul_of_nonneg_left hmono (by omega : (0 : Int) <= ((7 ^ n : Nat) : Int))
    have hre : ((7 ^ n : Nat) : Int) * (6 * kerSkew7 n M MT * (L1 * L2)) =
               6 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * (L1 * L2) := by grind
    rw [hre] at hm
    exact hm
  have hL1L2_nn : 0 <= L1 * L2 :=
    Int.mul_nonneg (intFinSum_nonneg (7 ^ n) (fun _ _ => int_sq_nonneg _))
                   (intFinSum_nonneg (7 ^ n) (fun _ _ => int_sq_nonneg _))
  have hm := Int.mul_le_mul_of_nonneg_left hStep2 (Int.mul_nonneg (by omega : (0 : Int) <= 6) hL1L2_nn)
  have hre : 6 * (L1 * L2) * (6 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * (L1 * L2)) =
             36 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * ((L1 * L1) * (L2 * L2)) := by grind
  rw [hre] at hm
  exact Int.le_trans hStep1 hm

/-- **MAIN THEOREM 3 (FULL 2D-COSET `F_7^n` SKEW-SYMMETRY ANNIHILATION COROLLARY)**:
    `(∑_h W_spec7 n f (h + h0) (M h + g0))^2 <= 36 * 7^n * kerSkew7 n M MT * L2(f)^4`! -/
theorem m04_f7n_2d_coset_skew_annihilation_cyc7 (n : Nat) (f : Nat → Int) (M MT : Nat → Nat)
    (h0 g0 : Nat) (hg0 : g0 < 7 ^ n)
    (hM_lt : ∀ x, x < 7 ^ n → M x < 7 ^ n) (hMT_lt : ∀ x, x < 7 ^ n → MT x < 7 ^ n)
    (hM_add : ∀ x y, x < 7 ^ n → y < 7 ^ n → M (f7Add n x y) = f7Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 7 ^ n → y < 7 ^ n → MT (f7Add n x y) = f7Add n (MT x) (MT y))
    (hadj : ∀ h b, h < 7 ^ n → b < 7 ^ n → f7Dot n (M h) b = f7Dot n h (MT b)) :
    let Phi := intFinSum (fun h => W_spec7 n f (f7Add n h h0) (f7Add n (M h) g0)) (7 ^ n)
    let L2 := L2_f7 n f
    Phi * Phi <= 36 * ((7 ^ n : Nat) : Int) * kerSkew7 n M MT * ((L2 * L2) * (L2 * L2)) := by
  intro Phi L2
  let f2 : Nat → Int := fun u => f (f7Add n u h0)
  have hL2_eq : L2_f7 n f2 = L2 := intFinSum_f7_translate (fun u => f u * f u) n h0
  have hPhi_eq : Phi = intFinSum (fun h => W_two7 n f f2 h (f7Add n (M h) g0)) (7 ^ n) := by
    unfold Phi W_spec7 W_two7 dft7 f2
    apply intFinSum_congr (7 ^ n)
    intro h _
    congr 1
    apply cyc7FinSum_congr (7 ^ n)
    intro x _
    dsimp only
    rw [f7Add_assoc]
  have hmain := m04_f7n_two_func_skew_annihilation_cyc7 n f f2 M MT g0 hg0 hM_lt hMT_lt hM_add hMT_add hadj
  rw [← hPhi_eq, hL2_eq] at hmain
  exact hmain

/-- **MAIN THEOREM 4 (EXACT CHAR-7 SYMMETRY & 1-LINE QUADRATIC POTENTIAL INTEGRATION ON `V = ker(M - MT)`)**:
    On `V := {x < 7^n : f7Sub n (M x) (MT x) = 0}`:
      * `⟨M h, d⟩ = ⟨h, M d⟩` (mod 7), AND
      * `Q(x) := (4 * ⟨M x, x⟩) % 7` (`2 * 4 ≡ 1 mod 7`) satisfies:
          **`(Q(x + h + d) + Q(x)) % 7 = (Q(x + h) + Q(x + d) + ⟨M h, d⟩) % 7`**! -/
theorem m04_f7n_kernel_symmetry_and_quad_potential (n : Nat) (M MT : Nat → Nat)
    (hM_lt : ∀ x, x < 7 ^ n → M x < 7 ^ n) (hMT_lt : ∀ x, x < 7 ^ n → MT x < 7 ^ n)
    (hM_add : ∀ x y, x < 7 ^ n → y < 7 ^ n → M (f7Add n x y) = f7Add n (M x) (M y))
    (hadj : ∀ h b, h < 7 ^ n → b < 7 ^ n → f7Dot n (M h) b = f7Dot n h (MT b))
    (x h d : Nat) (hx : x < 7 ^ n) (hh : h < 7 ^ n) (hd : d < 7 ^ n)
    (hVx : f7Sub n (M x) (MT x) = 0) (hVh : f7Sub n (M h) (MT h) = 0) (hVd : f7Sub n (M d) (MT d) = 0) :
    let Q : Nat → Nat := fun u => (4 * f7Dot n (M u) u) % 7
    f7Dot n (M h) d = f7Dot n h (M d) ∧
    (Q (f7Add n (f7Add n x d) h) + Q x) % 7 = (Q (f7Add n x h) + Q (f7Add n x d) + f7Dot n (M h) d) % 7 := by
  let _ := hVx
  intro Q
  have hM_eq_MT : ∀ u, u < 7 ^ n → f7Sub n (M u) (MT u) = 0 → M u = MT u := fun u hu h0 => by
    have hc := f7Sub_add_cancel n (M u) (MT u) (hM_lt u hu)
    rw [h0, f7Add_comm, f7Add_zero_right n _ (hMT_lt u hu)] at hc
    exact hc.symm
  have hsym : ∀ u v, u < 7 ^ n → v < 7 ^ n → f7Sub n (M v) (MT v) = 0 → f7Dot n (M u) v = f7Dot n u (M v) :=
    fun u v hu hv hVv => by
      rw [hadj u v hu hv, hM_eq_MT v hv hVv]
  have hsym_hd : f7Dot n (M h) d = f7Dot n h (M d) := hsym h d hh hd hVd
  refine ⟨hsym_hd, ?_⟩
  have hquad_add : ∀ u v, u < 7 ^ n → v < 7 ^ n → f7Sub n (M v) (MT v) = 0 →
      f7Dot n (M (f7Add n u v)) (f7Add n u v) = (f7Dot n (M u) u + f7Dot n (M v) v + 2 * f7Dot n (M u) v) % 7 := by
    intro u v hu hv hVv
    rw [hM_add u v hu hv, f7Dot_add_left, f7Dot_add_right, f7Dot_add_right, Nat.add_mod, Nat.mod_mod,
        Nat.mod_mod (f7Dot n (M v) u + _), ← Nat.add_mod]
    have hvu : f7Dot n (M v) u = f7Dot n (M u) v := by
      rw [f7Dot_comm, ← hsym u v hu hv hVv]
    rw [hvu]
    congr 1
    omega
  have hxd_lt : f7Add n x d < 7 ^ n := f7Add_lt n x d
  unfold Q
  rw [hquad_add (f7Add n x d) h hxd_lt hh hVh, hquad_add x d hx hd hVd, hquad_add x h hx hh hVh]
  rw [hM_add x d hx hd, f7Dot_add_left]
  let a := f7Dot n (M x) x
  let b := f7Dot n (M d) d
  let c := f7Dot n (M h) h
  let xd := f7Dot n (M x) d
  let xh := f7Dot n (M x) h
  let dh := f7Dot n (M d) h
  have hdh : f7Dot n (M h) d = dh := by
    unfold dh
    rw [hsym_hd, f7Dot_comm]
  change (4 * (((a + b + 2 * xd) % 7 + c + 2 * ((xh + dh) % 7)) % 7) % 7 + 4 * a % 7) % 7 =
         (4 * ((a + c + 2 * xh) % 7) % 7 + 4 * ((a + b + 2 * xd) % 7) % 7 + f7Dot n (M h) d) % 7
  rw [hdh]
  omega

/-! ### Part 3: Concrete Non-Vacuity & All-Dimension Sharpness Witnesses -/

/-- Non-vacuity witness for Main Theorems 2 and 3 with a strictly skew-symmetric symplectic
    operator on `F_7^2`: `J(x0, x1) = (6*x1, x0)`, `JT(x0, x1) = (x1, 6*x0)` satisfies all
    linearity and adjointness hypotheses with nonzero frequency shift `g0 = 7 < 49` and achieves
    maximal skew-kernel collapse `kerSkew7 2 J JT = 1 < 49 = 7^2`. -/
theorem nonvacuity_m04_f7_2_strict_skew_sym :
    ∃ (M MT : Nat → Nat) (h0 g0 : Nat),
      g0 < 7 ^ 2 ∧
      g0 ≠ 0 ∧
      h0 ≠ 0 ∧
      (∀ x, x < 7 ^ 2 → M x < 7 ^ 2) ∧
      (∀ x, x < 7 ^ 2 → MT x < 7 ^ 2) ∧
      (∀ x y, x < 7 ^ 2 → y < 7 ^ 2 → M (f7Add 2 x y) = f7Add 2 (M x) (M y)) ∧
      (∀ x y, x < 7 ^ 2 → y < 7 ^ 2 → MT (f7Add 2 x y) = f7Add 2 (MT x) (MT y)) ∧
      (∀ h b, h < 7 ^ 2 → b < 7 ^ 2 → f7Dot 2 (M h) b = f7Dot 2 h (MT b)) ∧
      kerSkew7 2 M MT = 1 := by
  let M : Nat → Nat := fun x => (6 * (x / 7)) % 7 + 7 * (x % 7)
  let MT : Nat → Nat := fun x => (x / 7) % 7 + 7 * ((6 * (x % 7)) % 7)
  refine ⟨M, MT, 1, 7, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; dsimp [M]; omega
  · intro x hx; dsimp [MT]; omega
  · intro x y hx hy
    have hx' : x < 49 := hx
    have hy' : y < 49 := hy
    dsimp [M, f7Add]
    have hmod_add : ∀ a b, (a % 7 + 7 * b) % 7 = a % 7 := fun a b => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv_add : ∀ a b, (a % 7 + 7 * b) / 7 = b := fun a b => by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hdiv_add, hmod_add, hmod_add, hmod_add, hdiv_add, hdiv_add]
    omega
  · intro x y hx hy
    have hx' : x < 49 := hx
    have hy' : y < 49 := hy
    dsimp [MT, f7Add]
    have hmod_add : ∀ a b, (a % 7 + 7 * b) % 7 = a % 7 := fun a b => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv_add : ∀ a b, (a % 7 + 7 * b) / 7 = b := fun a b => by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hdiv_add, hmod_add, hmod_add, hmod_add, hdiv_add, hdiv_add]
    simp only [Nat.mod_mod]
    omega
  · intro h b hh hb
    have hh' : h < 49 := hh
    have hb' : b < 49 := hb
    dsimp [M, MT, f7Dot]
    have h0 : h % 7 < 7 := Nat.mod_lt h (by omega)
    have h1 : h / 7 < 7 := by omega
    have b0 : b % 7 < 7 := Nat.mod_lt b (by omega)
    have b1 : b / 7 < 7 := by omega
    have hr1 : ((6 * (h / 7)) % 7 + 7 * (h % 7)) % 7 = (6 * (h / 7)) % 7 := by omega
    have hd1 : ((6 * (h / 7)) % 7 + 7 * (h % 7)) / 7 = h % 7 := by omega
    have hr2 : ((b / 7) % 7 + 7 * ((6 * (b % 7)) % 7)) % 7 = (b / 7) % 7 := by omega
    have hd2 : ((b / 7) % 7 + 7 * ((6 * (b % 7)) % 7)) / 7 = (6 * (b % 7)) % 7 := by omega
    rw [hr1, hd1, hr2, hd2]
    simp only [Nat.mod_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt b1]
    rw [Nat.add_mod, Nat.add_mod (h % 7 * (b / 7))]
    simp only [Nat.mod_mod]
    have hm1 : (6 * (h / 7)) % 7 * (b % 7) % 7 = (6 * (h / 7) * (b % 7)) % 7 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm3 : (h / 7) * ((6 * (b % 7)) % 7) % 7 = ((h / 7) * (6 * (b % 7))) % 7 := by
      rw [Nat.mul_mod, Nat.mod_mod (6 * (b % 7)), ← Nat.mul_mod]
    rw [hm1, hm3, ← Nat.add_mod, ← Nat.add_mod]
    congr 1
    have hc : 6 * (h / 7) * (b % 7) = (h / 7) * (6 * (b % 7)) := by
      rw [Nat.mul_comm 6 (h / 7), Nat.mul_assoc]
    rw [hc, Nat.add_comm]
  · decide

/-- All-dimension non-vacuity and exact sharpness of the constant `36` in Main Theorems 2 and 3:
    for EVERY `n : Nat`, taking `f1 = f2 ≡ 1`, `M = MT ≡ 0`, `h0 = g0 = 0` satisfies all hypotheses
    and attains exact equality
    `Phi * Phi = 36 * (7^n) * kerSkew7 n M MT * (L1^2 * L2^2)`. -/
theorem nonvacuity_m04_f7_all_dim_sharp_const (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let Z0 : Nat → Nat := fun _ => 0
    let Phi := intFinSum (fun h => W_spec7 n f (f7Add n h 0) (f7Add n (Z0 h) 0)) (7 ^ n)
    let L2 := L2_f7 n f
    (0 < 7 ^ n) ∧
    (∀ x, x < 7 ^ n → Z0 x < 7 ^ n) ∧
    (∀ x y, x < 7 ^ n → y < 7 ^ n → Z0 (f7Add n x y) = f7Add n (Z0 x) (Z0 y)) ∧
    (∀ h b, h < 7 ^ n → b < 7 ^ n → f7Dot n (Z0 h) b = f7Dot n h (Z0 b)) ∧
    Phi * Phi = 36 * ((7 ^ n : Nat) : Int) * kerSkew7 n Z0 Z0 * ((L2 * L2) * (L2 * L2)) := by
  intro f Z0 Phi L2
  have hpos : 0 < 7 ^ n := Nat.pow_pos (by omega)
  have hadd0 : f7Add n 0 0 = 0 := f7Add_zero_right n 0 hpos
  have hneg0 : f7Neg n 0 = 0 := by
    have h1 := f7Add_neg_self n 0
    rw [f7Add_comm, f7Add_zero_right n _ (f7Neg_lt n 0)] at h1
    exact h1
  have hsub0 : f7Sub n 0 0 = 0 := by
    unfold f7Sub
    rw [hneg0, hadd0]
  have hdot0 : ∀ m y, f7Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; unfold f7Dot; simp [ih]
  refine ⟨hpos, fun _ _ => hpos, fun _ _ _ _ => hadd0.symm, fun h b _ _ => ?_, ?_⟩
  · dsimp [Z0]
    rw [hdot0, f7Dot_comm, hdot0]
  · have hsum_const : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
      intro c k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        simp only [intFinSum]
        rw [ihr, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    have hL2 : L2 = ((7 ^ n : Nat) : Int) := by
      unfold L2 L2_f7 f
      rw [hsum_const (1 * 1) (7 ^ n)]
      simp
    have hker : kerSkew7 n Z0 Z0 = ((7 ^ n : Nat) : Int) := by
      unfold kerSkew7 Z0
      simp only [hsub0, ite_true]
      rw [hsum_const 1 (7 ^ n), Int.mul_one]
    have hcyc_ones : ∀ k, cyc7FinSum (fun _ => (⟨1, 0, 0, 0, 0, 0, 0⟩ : Cyc7)) k =
        ⟨(k : Int), 0, 0, 0, 0, 0, 0⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [cyc7FinSum]
        rw [ihr]
        simp only [c7Add, Int.add_zero, Int.natCast_add, Int.natCast_one]
    have hW : ∀ h, W_spec7 n f (f7Add n h 0) (f7Add n (Z0 h) 0) =
        6 * (((7 ^ n : Nat) : Int) * ((7 ^ n : Nat) : Int)) := by
      intro h
      unfold W_spec7 W_two7 dft7 f Z0
      rw [hadd0]
      have hdft : cyc7FinSum (fun x => c7Scale (1 * 1) (zeta7Pow (f7Dot n 0 x))) (7 ^ n) =
          ⟨((7 ^ n : Nat) : Int), 0, 0, 0, 0, 0, 0⟩ := by
        have hc : cyc7FinSum (fun x => c7Scale (1 * 1) (zeta7Pow (f7Dot n 0 x))) (7 ^ n) =
            cyc7FinSum (fun _ => (⟨1, 0, 0, 0, 0, 0, 0⟩ : Cyc7)) (7 ^ n) := by
          apply cyc7FinSum_congr (7 ^ n)
          intro x _
          rw [hdot0]
          rfl
        rw [hc, hcyc_ones]
      rw [hdft]
      simp [gnorm7, c7Trace, c7Mul, c7Conj]
    have hPhi : Phi = ((7 ^ n : Nat) : Int) * (6 * (((7 ^ n : Nat) : Int) * ((7 ^ n : Nat) : Int))) := by
      unfold Phi
      rw [intFinSum_congr (7 ^ n) (fun h _ => hW h), hsum_const]
    rw [hPhi, hker, hL2]
    grind

/-- Concrete non-vacuity witness for Main Theorem 4 on `F_7^1` with `M = MT = id`,
    distinct kernel elements `x = 1, h = 2, d = 3 ∈ ker(M - MT)`, and nonzero bilinear pairing
    `f7Dot 1 (M h) d = 6 ≠ 0`. -/
theorem nonvacuity_m04_f7_1_quad_potential :
    ∃ (M MT : Nat → Nat) (x h d : Nat),
      (∀ u, u < 7 ^ 1 → M u < 7 ^ 1) ∧
      (∀ u, u < 7 ^ 1 → MT u < 7 ^ 1) ∧
      (∀ u v, u < 7 ^ 1 → v < 7 ^ 1 → M (f7Add 1 u v) = f7Add 1 (M u) (M v)) ∧
      (∀ u v, u < 7 ^ 1 → v < 7 ^ 1 → f7Dot 1 (M u) v = f7Dot 1 u (MT v)) ∧
      x < 7 ^ 1 ∧ h < 7 ^ 1 ∧ d < 7 ^ 1 ∧
      f7Sub 1 (M x) (MT x) = 0 ∧ f7Sub 1 (M h) (MT h) = 0 ∧ f7Sub 1 (M d) (MT d) = 0 ∧
      f7Dot 1 (M h) d = 6 := by
  refine ⟨id, id, 1, 2, 3, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩
  · intro u hu; exact hu
  · intro u hu; exact hu
  · intro u v _ _; rfl
  · intro u v _ _; rfl

end Erdos142.M04_F7n_SkewSymmetryAnnihilation
