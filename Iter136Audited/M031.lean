set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M031 — Exact `F_5^n` Quadratic-Phase Symmetry, `U^3` Invariance & `Z[ζ_5]` Harmonic Analysis

- **Original atlas filename:** `F5_LinearitySymmetry_Zeta5.lean`
- **Namespace:** `Erdos142.F5LinearSymmetry`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `REVISED_DEFECT_REFUTED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction & defects found:**
The unedited draft extract failed Lean 4.36.0 Core compilation on `Cyc5.conj_conj`
(redundant `refine ⟨?_, ?_, ?_⟩ <;> omega` after `simp [conj]` already closed all
goals), `Cyc5.galoisNorm_mul_conj_eq_sq` (unmatched `rw` pattern), multiple single-line
`have ... := by ...; ...` tactic-sequencing syntax errors, and an unused `simp`
argument in `Cyc5.zetaPow_mod`. More importantly, forensic audit found a genuine
mathematical defect and an unfinished truncation at the end of Part 4:

1. **All 82 mathematically true original theorems (Parts 1–3 and Part 4 through
   `f5_parseval_c5`) are preserved verbatim without weakening** in standalone
   zero-import Lean 4.36.0 Core.
2. **Defect 1 (Mathematically FALSE statement & unfinished placeholder proof in raw
   `f5_corrC5_hat`):** The raw draft stated
   `hat5 n (corrC5 n g) gam = Cyc5.mul (hat5 n g gam) (Cyc5.conj (hat5 n g gam))`
   for arbitrary `g : Nat → Cyc5` and aborted mid-proof with a placeholder after
   noting a character-sign mismatch. That raw statement is **mathematically FALSE**:
   at `n = 1`, `gam = 1`, `g x = chi5 1 1 x`, the left-hand side evaluates to
   `Cyc5.ofInt 25` while the right-hand side evaluates to `Cyc5.zero`. We formally
   prove this refutation (`defect_f5_corrC5_hat_original_refuted`), prove the exact
   corrected identity with negated frequency (`f5_corrC5_hat_corrected`:
   `hat5 n (corrC5 n g) gam = hat5 n g (f5Neg n gam) * conj (hat5 n g (f5Neg n gam))`),
   and prove `f5_corrC5_hat_ofInt` establishing that the sign-free formula does hold
   when restricted to integer-valued functions `g = Cyc5.ofInt ∘ f`.
3. **Completion of truncated Part 4:** The raw extract ended at `f5_corrC5_hat` before
   stating the `Cyc5` `U^2` Parseval/inverse and symmetry-lift theorems advertised by
   its Part 4 heading. Using the exact definitions already introduced in Parts 1–4, we
   additionally prove the exact `U^2`-to-Galois-`ℓ^4` identity (`f5_U2_c5_eq_galois_l4`),
   the exact constant-1 `U^2` inverse theorem for `Cyc5`-valued functions
   (`f5_U2_c5_inverse_exists`, `nonvacuity_f5_U2_c5_inverse`), the exact `U^2`
   reduction for symmetric derivative maps (`f5_symm_linear_to_U2_c5`), and the full
   characteristic-5 symmetry-to-quadratic-correlation lift
   (`f5_symm_linear_to_quad_corr`, `nonvacuity_f5_symm_quad_corr`).

**Exact formal boundary:** This module machine-checks exact `Z[ζ_5]` arithmetic and
Galois-norm inequalities, exact `F_5^n` matrix adjointness, characteristic-5 symmetric
matrix surjectivity `matSym5 (matScale3 S) = S` (zero non-classical quadratic-phase
obstruction), exact `U^3` quadratic-phase invariance, `F_5^n` Fourier inversion,
Parseval, the corrected autocorrelation transform, the `Cyc5` `U^2` inverse theorem,
and the symmetry step lifting any symmetric linear derivative-frequency map `h ↦ S h`
to correlation with a classical quadratic+linear phase. It does NOT formalize the
Balog-Szemerédi-Gowers / Freiman-Ruzsa additive-combinatorics step producing `S` from
a large `U^3` norm, and does NOT resolve Erdős Problem #142.
-/

namespace Erdos142.F5LinearSymmetry

/-! ### Part 1: Exact 5th Cyclotomic Ring `Z[ζ_5]` & Finite Sums -/

structure Cyc5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq

namespace Cyc5

def zero : Cyc5 := ⟨0, 0, 0, 0⟩
def one  : Cyc5 := ⟨1, 0, 0, 0⟩
def z1   : Cyc5 := ⟨0, 1, 0, 0⟩
def z2   : Cyc5 := ⟨0, 0, 1, 0⟩
def z3   : Cyc5 := ⟨0, 0, 0, 1⟩
def z4   : Cyc5 := ⟨-1, -1, -1, -1⟩
def ofInt (c : Int) : Cyc5 := ⟨c, 0, 0, 0⟩
def add (u v : Cyc5) : Cyc5 := ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3⟩

def mul (u v : Cyc5) : Cyc5 :=
  let c0 := u.a0 * v.a0
  let c1 := u.a0 * v.a1 + u.a1 * v.a0
  let c2 := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3 := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4 := u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1
  let c5 := u.a2 * v.a3 + u.a3 * v.a2
  let c6 := u.a3 * v.a3
  ⟨c0 + c5 - c4, c1 + c6 - c4, c2 - c4, c3 - c4⟩

def conj (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a1, -u.a1, u.a3 - u.a1, u.a2 - u.a1⟩
def galois2 (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a2, u.a3 - u.a2, u.a1 - u.a2, -u.a2⟩
def tr (u : Cyc5) : Int := 4 * u.a0 - u.a1 - u.a2 - u.a3
def galoisNorm (u : Cyc5) : Int := let p := mul u (conj u); 2 * p.a0 - p.a2

theorem add_zero (u : Cyc5) : add u zero = u := by
  cases u
  simp [add, zero]

theorem zero_add (u : Cyc5) : add zero u = u := by
  cases u
  simp [add, zero]

theorem mul_zero (u : Cyc5) : mul u zero = zero := by
  cases u
  simp [mul, zero]

theorem zero_mul (u : Cyc5) : mul zero u = zero := by
  cases u
  simp [mul, zero]

theorem mul_one (u : Cyc5) : mul u one = u := by
  cases u
  simp [mul, one]

theorem one_mul (u : Cyc5) : mul one u = u := by
  cases u
  simp [mul, one]

theorem mul_comm (u v : Cyc5) : mul u v = mul v u := by
  cases u
  cases v
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc5) : mul (mul u v) w = mul u (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_four_swap (x1 y1 x2 y2 : Cyc5) :
    mul (mul x1 y1) (mul x2 y2) = mul (mul x1 x2) (mul y1 y2) := by
  calc
    mul (mul x1 y1) (mul x2 y2)
        = mul x1 (mul y1 (mul x2 y2)) := by rw [mul_assoc]
    _ = mul x1 (mul (mul y1 x2) y2) := by rw [← mul_assoc y1 x2 y2]
    _ = mul x1 (mul (mul x2 y1) y2) := by rw [mul_comm y1 x2]
    _ = mul x1 (mul x2 (mul y1 y2)) := by rw [mul_assoc x2 y1 y2]
    _ = mul (mul x1 x2) (mul y1 y2) := by rw [← mul_assoc]

theorem mul_add (u v w : Cyc5) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc5) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc5) : conj (add u v) = add (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc5) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc5) : conj (conj u) = u := by
  cases u
  simp [conj]

theorem conj_ofInt (c : Int) : conj (ofInt c) = ofInt c := by
  simp [conj, ofInt]

theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 2 * (c * c) := by
  unfold galoisNorm mul conj ofInt
  dsimp only
  grind

theorem tr_add (u v : Cyc5) : tr (add u v) = tr u + tr v := by
  cases u
  cases v
  simp [tr, add]
  omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc5) : tr (mul u (conj u)) = 2 * galoisNorm u := by
  cases u
  unfold tr galoisNorm mul conj
  dsimp only
  grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem galoisNorm_nonneg (u : Cyc5) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 =>
    unfold galoisNorm mul conj
    dsimp only
    have h1 := int_sq_nonneg (a0 - a1)
    have h2 := int_sq_nonneg (a0 - a2)
    have h3 := int_sq_nonneg (a0 - a3)
    have h4 := int_sq_nonneg (a1 - a2)
    have h5 := int_sq_nonneg (a1 - a3)
    have h6 := int_sq_nonneg (a2 - a3)
    have h7 := int_sq_nonneg a0
    have h8 := int_sq_nonneg a1
    have h9 := int_sq_nonneg a2
    have h10 := int_sq_nonneg a3
    have hid :
        2 * (2 * (a0 * (a0 - a1) + (a2 * (a2 - a1) + a3 * (a3 - a1)) -
                  (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1)) -
             (a0 * (a3 - a1) + a1 * -a1 + a2 * (a0 - a1) -
              (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1))) =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) +
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 := by grind
    omega

theorem galoisNorm_mul_conj_eq_sq (u : Cyc5) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj]
    calc
      mul (mul u (conj u)) (mul (conj u) u)
          = mul u (mul (conj u) (mul (conj u) u)) := by rw [mul_assoc]
      _ = mul u (mul (mul (conj u) (conj u)) u) := by rw [← mul_assoc (conj u) (conj u) u]
      _ = mul u (mul u (mul (conj u) (conj u))) := by rw [mul_comm (mul (conj u) (conj u)) u]
      _ = mul (mul u u) (mul (conj u) (conj u)) := by rw [← mul_assoc]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc5) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = galoisNorm (mul u (galois2 u)) := by
    cases u
    unfold galoisNorm mul conj galois2
    dsimp only
    grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => one
  | 1 => z1
  | 2 => z2
  | 3 => z3
  | _ => z4

theorem zetaPow_mod (r : Nat) : zetaPow (r % 5) = zetaPow r := by
  unfold zetaPow
  simp

theorem zetaPow_add_fin : ∀ r1 r2 : Fin 5, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 5, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 5, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 5, conj (zetaPow r.val) = zetaPow (5 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (4 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 5, Nat.mod_lt r (by omega)⟩
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (4 * r), ← zetaPow_mod (5 - r % 5)]
  have hm : (5 - r % 5) % 5 = (4 * r) % 5 := by omega
  rw [hm]

theorem zetaPow_mul_conj (r : Nat) : mul (zetaPow r) (conj (zetaPow r)) = one := by
  rw [zetaPow_conj, ← zetaPow_add]
  have h5 : (r + 4 * r) % 5 = 0 := by omega
  rw [← zetaPow_mod, h5]
  rfl

theorem galoisNorm_mul_zetaPow (r : Nat) (u : Cyc5) : galoisNorm (mul (zetaPow r) u) = galoisNorm u := by
  unfold galoisNorm
  have h1 : mul (mul (zetaPow r) u) (conj (mul (zetaPow r) u)) = mul u (conj u) := by
    rw [conj_mul]
    calc
      mul (mul (zetaPow r) u) (mul (conj (zetaPow r)) (conj u))
          = mul (zetaPow r) (mul u (mul (conj (zetaPow r)) (conj u))) := by rw [mul_assoc]
      _ = mul (zetaPow r) (mul (mul (conj (zetaPow r)) (conj u)) u) := by rw [mul_comm u]
      _ = mul (zetaPow r) (mul (conj (zetaPow r)) (mul (conj u) u)) := by rw [mul_assoc]
      _ = mul (mul (zetaPow r) (conj (zetaPow r))) (mul (conj u) u) := by rw [← mul_assoc]
      _ = mul one (mul (conj u) u) := by rw [zetaPow_mul_conj]
      _ = mul (conj u) u := by rw [one_mul]
      _ = mul u (conj u) := by rw [mul_comm]
  rw [h1]

end Cyc5

/-! ### Part 2: `F_5^n` Vector Arithmetic & Exact Matrix Algebra over `F_5` -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_add (f g : Nat → Nat) : ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) : ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m = natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_mod5_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 5 = g i % 5) → natFinSum f k % 5 = natFinSum g k % 5
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [Nat.add_mod, natFinSum_mod5_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 5) * (x % 5) + f5Dot n (a / 5) (x / 5)) % 5

def chi5 (n a x : Nat) : Cyc5 := Cyc5.zetaPow (f5Dot n a x)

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

theorem f5Add_sub_cancel (n z x : Nat) (hz : z < 5 ^ n) : f5Add n x (f5Sub n z x) = z := by
  unfold f5Sub
  rw [f5Add_comm n z (f5Neg n x), ← f5Add_assoc, f5Add_neg_self, f5Add_comm, f5Add_zero_right n z hz]

theorem f5Sub_eq_zero_iff (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) : f5Sub n a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have h1 := f5Add_sub_cancel n a b ha
    rw [h0, f5Add_zero_right n b hb] at h1
    exact h1.symm
  · intro heq
    subst heq
    exact f5Add_neg_self n a

theorem f5Dot_comm : ∀ n a x, f5Dot n a x = f5Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Dot]
    rw [f5Dot_comm n (a / 5) (x / 5), Nat.mul_comm (a % 5) (x % 5)]

theorem f5Dot_add_right : ∀ n a x y, f5Dot n a (f5Add n x y) = (f5Dot n a x + f5Dot n a y) % 5
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f5Add, f5Dot]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    rw [hm, hd, f5Dot_add_right n (a / 5) (x / 5) (y / 5)]
    have h1 : (a % 5 * ((x % 5 + y % 5) % 5)) % 5 = (a % 5 * (x % 5) + a % 5 * (y % 5)) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod, Nat.mul_add]
    rw [Nat.add_mod (a % 5 * _), h1, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((a % 5 * (x % 5) + f5Dot n (a / 5) (x / 5)) % 5), Nat.mod_mod, Nat.mod_mod,
        ← Nat.add_mod]
    congr 1
    omega

theorem f5Dot_neg_right : ∀ n a x, f5Dot n a (f5Neg n x) = (4 * f5Dot n a x) % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Neg, f5Dot]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Dot_neg_right n (a / 5) (x / 5)]
    have hq : (5 - x % 5) % 5 = (4 * (x % 5)) % 5 := by omega
    rw [hq]
    have h1 : (a % 5 * ((4 * (x % 5)) % 5)) % 5 = (4 * (a % 5 * (x % 5))) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod (4 * (x % 5)), ← Nat.mul_mod]
      congr 1
      grind
    rw [Nat.add_mod (a % 5 * _), h1, Nat.mod_mod, ← Nat.add_mod,
        Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    grind

theorem chi5_comm (n a x : Nat) : chi5 n a x = chi5 n x a := by
  unfold chi5
  rw [f5Dot_comm]

theorem chi5_add_right (n a x y : Nat) : chi5 n a (f5Add n x y) = Cyc5.mul (chi5 n a x) (chi5 n a y) := by
  unfold chi5
  rw [f5Dot_add_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]

theorem chi5_add_left (n a b x : Nat) : chi5 n (f5Add n a b) x = Cyc5.mul (chi5 n a x) (chi5 n b x) := by
  rw [chi5_comm, chi5_add_right, chi5_comm n x a, chi5_comm n x b]

theorem chi5_conj (n a x : Nat) : Cyc5.conj (chi5 n a x) = chi5 n a (f5Neg n x) := by
  unfold chi5
  rw [f5Dot_neg_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_conj]

theorem chi5_neg_left (n a x : Nat) : chi5 n (f5Neg n a) x = Cyc5.conj (chi5 n a x) := by
  rw [chi5_comm, ← chi5_conj, chi5_comm]

theorem chi5_neg_neg (n a x : Nat) : chi5 n (f5Neg n a) (f5Neg n x) = chi5 n a x := by
  rw [← chi5_conj, chi5_neg_left, Cyc5.conj_conj]

theorem chi5_sub_left (n a b x : Nat) : chi5 n (f5Sub n a b) x = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) := by
  rw [chi5_comm, chi5_comm n a x, chi5_comm n b x, f5Sub, chi5_add_right, chi5_conj]

theorem chi5_mul_conj (n a x : Nat) : Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n a x)) = Cyc5.one :=
  Cyc5.zetaPow_mul_conj (f5Dot n a x)

/-- Extract the `i`-th base-5 digit of `x`. -/
def getDigit5 (x i : Nat) : Nat := (x / 5 ^ i) % 5

theorem f5Dot_eq_natFinSum : ∀ n a x, f5Dot n a x = natFinSum (fun i => getDigit5 a i * getDigit5 x i) n % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Dot]
    rw [f5Dot_eq_natFinSum n (a / 5) (x / 5)]
    have hshift : ∀ k, natFinSum (fun i => getDigit5 a i * getDigit5 x i) (k + 1) =
                       (a % 5) * (x % 5) + natFinSum (fun i => getDigit5 (a / 5) i * getDigit5 (x / 5) i) k := by
      intro k
      induction k with
      | zero => simp [natFinSum, getDigit5]
      | succ r ihr =>
        have hstep : natFinSum (fun i => getDigit5 a i * getDigit5 x i) (r + 1 + 1) =
                     natFinSum (fun i => getDigit5 a i * getDigit5 x i) (r + 1) +
                     getDigit5 a (r + 1) * getDigit5 x (r + 1) := rfl
        have hstep2 : natFinSum (fun i => getDigit5 (a / 5) i * getDigit5 (x / 5) i) (r + 1) =
                      natFinSum (fun i => getDigit5 (a / 5) i * getDigit5 (x / 5) i) r +
                      getDigit5 (a / 5) r * getDigit5 (x / 5) r := rfl
        rw [hstep, ihr, hstep2]
        have hga : getDigit5 a (r + 1) = getDigit5 (a / 5) r := by
          unfold getDigit5
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        have hgx : getDigit5 x (r + 1) = getDigit5 (x / 5) r := by
          unfold getDigit5
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hga, hgx]
        omega
    rw [hshift n, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Matrix-vector multiplication `(M x) ∈ {0, ..., 5^n - 1}` over `F_5`. -/
def dotRow5 (M : Nat → Nat → Nat) (x i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (dotRow5 M x i k + M i k * getDigit5 x k) % 5

def matVec5Aux (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => matVec5Aux n M x k + dotRow5 M x k n * 5 ^ k

def matVec5 (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : Nat := matVec5Aux n M x n
def matTrans5 (M : Nat → Nat → Nat) (i j : Nat) : Nat := M j i
def matSym5 (M : Nat → Nat → Nat) (i j : Nat) : Nat := (M i j + M j i) % 5
def matScale3 (M : Nat → Nat → Nat) (i j : Nat) : Nat := (3 * M i j) % 5

theorem dotRow5_lt5 (M : Nat → Nat → Nat) (x i : Nat) : ∀ k, dotRow5 M x i k < 5
  | 0 => by simp [dotRow5]
  | k + 1 => by
    simp only [dotRow5]
    exact Nat.mod_lt _ (by omega)

theorem dotRow5_eq_natFinSum (M : Nat → Nat → Nat) (x i : Nat) :
    ∀ k, dotRow5 M x i k = natFinSum (fun j => M i j * getDigit5 x j) k % 5
  | 0 => rfl
  | k + 1 => by
    simp only [dotRow5, natFinSum]
    rw [dotRow5_eq_natFinSum M x i k, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem matVec5Aux_lt (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : ∀ k, matVec5Aux n M x k < 5 ^ k
  | 0 => by simp [matVec5Aux]
  | k + 1 => by
    simp only [matVec5Aux, Nat.pow_succ]
    have hlt := matVec5Aux_lt n M x k
    have hd := dotRow5_lt5 M x k n
    have hmul : dotRow5 M x k n * 5 ^ k <= 4 * 5 ^ k := Nat.mul_le_mul_right (5 ^ k) (by omega)
    omega

theorem getDigit5_matVec5Aux (n : Nat) (M : Nat → Nat → Nat) (x : Nat) :
    ∀ k i, i < k → getDigit5 (matVec5Aux n M x k) i = dotRow5 M x i n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    simp only [matVec5Aux]
    by_cases heq : i = k
    · subst heq
      unfold getDigit5
      have hlt : matVec5Aux n M x i < 5 ^ i := matVec5Aux_lt n M x i
      have hdiv : (matVec5Aux n M x i + dotRow5 M x i n * 5 ^ i) / 5 ^ i = dotRow5 M x i n := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (dotRow5_lt5 M x i n)]
    · have ih := getDigit5_matVec5Aux n M x k i (by omega)
      unfold getDigit5 at ih ⊢
      have hsplit : 5 ^ k = 5 * 5 ^ (k - 1 - i) * 5 ^ i := by
        have he : k = (k - 1 - i) + 1 + i := by omega
        calc
          5 ^ k = 5 ^ ((k - 1 - i) + 1 + i) := by rw [← he]
          _ = 5 ^ (k - 1 - i) * 5 ^ 1 * 5 ^ i := by rw [Nat.pow_add, Nat.pow_add]
          _ = 5 * 5 ^ (k - 1 - i) * 5 ^ i := by rw [Nat.pow_one]; grind
      have hdiv : (matVec5Aux n M x k + dotRow5 M x k n * 5 ^ k) / 5 ^ i =
                  matVec5Aux n M x k / 5 ^ i + 5 * (dotRow5 M x k n * 5 ^ (k - 1 - i)) := by
        have hm : dotRow5 M x k n * 5 ^ k = (5 * (dotRow5 M x k n * 5 ^ (k - 1 - i))) * 5 ^ i := by
          rw [hsplit]
          grind
        rw [hm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih

theorem nat_mul3_mod5_left (a b c : Nat) : ((a % 5) * b * c) % 5 = (a * b * c) % 5 := by
  have h1 : ((a % 5) * b) % 5 = (a * b) % 5 := by
    rw [Nat.mul_mod (a % 5) b, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod ((a % 5) * b) c, h1, ← Nat.mul_mod]

theorem f5Dot_matVec5_eq_sum2 (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    f5Dot n (matVec5 n M x) y = natFinSum (fun i => natFinSum (fun j => M i j * getDigit5 x j * getDigit5 y i) n) n % 5 := by
  rw [f5Dot_eq_natFinSum]
  apply natFinSum_mod5_congr n
  intro i hi
  unfold matVec5
  rw [getDigit5_matVec5Aux n M x n i hi, dotRow5_eq_natFinSum, Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod, ← natFinSum_mul_right]

/-- **EXACT ADJOINTNESS OF `F_5^n` MATRIX MULTIPLICATION**:
    `f5Dot n (matVec5 n M x) y = f5Dot n x (matVec5 n (matTrans5 M) y)` and
    `chi5 n (matVec5 n M x) y = chi5 n x (matVec5 n (matTrans5 M) y)`. -/
theorem f5Dot_matVec5_adj (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    f5Dot n (matVec5 n M x) y = f5Dot n x (matVec5 n (matTrans5 M) y) := by
  rw [f5Dot_matVec5_eq_sum2, f5Dot_comm n x (matVec5 n (matTrans5 M) y),
      f5Dot_matVec5_eq_sum2, natFinSum_swap]
  congr 1
  apply natFinSum_congr n
  intro j _
  apply natFinSum_congr n
  intro i _
  unfold matTrans5
  grind

theorem chi5_matVec5_adj (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    chi5 n (matVec5 n M x) y = chi5 n x (matVec5 n (matTrans5 M) y) := by
  unfold chi5
  rw [f5Dot_matVec5_adj]

theorem chi5_matVec5_add (n : Nat) (M : Nat → Nat → Nat) (x h y : Nat) :
    chi5 n (matVec5 n M (f5Add n x h)) y = Cyc5.mul (chi5 n (matVec5 n M x) y) (chi5 n (matVec5 n M h) y) := by
  rw [chi5_matVec5_adj, chi5_add_left, ← chi5_matVec5_adj, ← chi5_matVec5_adj]

theorem chi5_matSym5 (n : Nat) (U : Nat → Nat → Nat) (h x : Nat) :
    chi5 n (matVec5 n (matSym5 U) h) x = Cyc5.mul (chi5 n (matVec5 n U h) x) (chi5 n (matVec5 n U x) h) := by
  unfold chi5
  rw [← Cyc5.zetaPow_add, ← Cyc5.zetaPow_mod (f5Dot n (matVec5 n U h) x + f5Dot n (matVec5 n U x) h)]
  congr 1
  rw [f5Dot_matVec5_eq_sum2, f5Dot_matVec5_eq_sum2, f5Dot_matVec5_adj n U x h,
      f5Dot_comm n x (matVec5 n (matTrans5 U) h), f5Dot_matVec5_eq_sum2,
      Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod5_congr n
  intro i _
  rw [← natFinSum_add]
  apply natFinSum_mod5_congr n
  intro j _
  unfold matSym5 matTrans5
  rw [nat_mul3_mod5_left]
  congr 1
  grind

/-! ### Part 3: Quadratic Phases, Characteristic-5 Symmetry Surjectivity & `U^3` Invariance -/

/-- Classical quadratic phase `χ_5(U x, x) = ζ_5^{⟨U x, x⟩}` on `F_5^n`. -/
def quadChi5 (n : Nat) (U : Nat → Nat → Nat) (x : Nat) : Cyc5 :=
  chi5 n (matVec5 n U x) x

theorem quadChi5_mul_conj (n : Nat) (U : Nat → Nat → Nat) (x : Nat) :
    Cyc5.mul (quadChi5 n U x) (Cyc5.conj (quadChi5 n U x)) = Cyc5.one :=
  chi5_mul_conj n (matVec5 n U x) x

/-- **THEOREM 1 (EXACT `F_5^n` QUADRATIC PHASE DERIVATIVE IDENTITY)**:
    For EVERY `n × n` matrix `U` over `F_5` and EVERY `x, h`:
      `quadChi5 n U (x + h) * conj (quadChi5 n U x) = quadChi5 n U h * chi5 n (matVec5 n (matSym5 U) h) x`. -/
theorem quadChi5_deriv (n : Nat) (U : Nat → Nat → Nat) (x h : Nat) :
    Cyc5.mul (quadChi5 n U (f5Add n x h)) (Cyc5.conj (quadChi5 n U x)) =
      Cyc5.mul (quadChi5 n U h) (chi5 n (matVec5 n (matSym5 U) h) x) := by
  unfold quadChi5
  rw [chi5_matVec5_add, chi5_add_right, chi5_add_right, chi5_matSym5]
  let A := chi5 n (matVec5 n U x) x
  let B := chi5 n (matVec5 n U x) h
  let C := chi5 n (matVec5 n U h) x
  let D := chi5 n (matVec5 n U h) h
  have hAA : Cyc5.mul A (Cyc5.conj A) = Cyc5.one := chi5_mul_conj n _ _
  show Cyc5.mul (Cyc5.mul (Cyc5.mul A B) (Cyc5.mul C D)) (Cyc5.conj A) = Cyc5.mul D (Cyc5.mul C B)
  rw [Cyc5.mul_assoc (Cyc5.mul A B), Cyc5.mul_comm (Cyc5.mul C D), ← Cyc5.mul_assoc (Cyc5.mul A B),
      Cyc5.mul_assoc A B, Cyc5.mul_comm B (Cyc5.conj A), ← Cyc5.mul_assoc A (Cyc5.conj A),
      hAA, Cyc5.one_mul, Cyc5.mul_comm B, Cyc5.mul_assoc C D B, Cyc5.mul_comm D B,
      ← Cyc5.mul_assoc C B D, Cyc5.mul_comm]

/-- **THEOREM 2 (CHARACTERISTIC-5 SYMMETRY SURJECTIVITY — ZERO NON-CLASSICAL OBSTRUCTION!)**:
    For EVERY symmetric matrix `S` over `F_5` (`∀ i j, S i j % 5 = S j i % 5`), EVEN WITH ARBITRARY
    NONZERO DIAGONAL, `quadChi5 n (matScale3 S)` has exact derivative `chi5 n (matVec5 n S h) x`! -/
theorem chi5_matSym5_scale3_of_symm (n : Nat) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 5 = S j i % 5) (h x : Nat) :
    chi5 n (matVec5 n (matSym5 (matScale3 S)) h) x = chi5 n (matVec5 n S h) x := by
  unfold chi5
  congr 1
  rw [f5Dot_matVec5_eq_sum2, f5Dot_matVec5_eq_sum2]
  apply natFinSum_mod5_congr n
  intro i _
  apply natFinSum_mod5_congr n
  intro j _
  unfold matSym5 matScale3
  have h1 : ((3 * S i j) % 5 + (3 * S j i) % 5) % 5 = S i j % 5 := by
    have hij := hsym i j
    omega
  rw [h1, nat_mul3_mod5_left]

theorem quadChi5_deriv_of_symm (n : Nat) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 5 = S j i % 5) (x h : Nat) :
    Cyc5.mul (quadChi5 n (matScale3 S) (f5Add n x h)) (Cyc5.conj (quadChi5 n (matScale3 S) x)) =
      Cyc5.mul (quadChi5 n (matScale3 S) h) (chi5 n (matVec5 n S h) x) := by
  rw [quadChi5_deriv, chi5_matSym5_scale3_of_symm n S hsym]

/-! ### Part 4: `Cyc5` Harmonic Analysis, `U^3` Quadratic Invariance, Defect Refutation & Symmetry-to-Quadratic Lift -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

theorem intFinSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

theorem intFinSum_mono {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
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

theorem intFinSum_f5Neg_eq :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f5Neg n x)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f => by simp [intFinSum, f5Neg]
  | n + 1, f => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Neg (n + 1) (r + 5 * q))) (5 ^ n) =
        intFinSum (fun q => f ((5 - r) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Neg (n + 1) (r + 5 * q)) = f ((5 - r) % 5 + 5 * f5Neg n q) := by
        intro q _
        simp only [f5Neg]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Neg_eq n (fun q => f ((5 - r) % 5 + 5 * q))
    rw [intFinSum_congr 5 hin]
    have r0 : (5 - 0) % 5 = 0 := rfl
    have r1 : (5 - 1) % 5 = 4 := rfl
    have r2 : (5 - 2) % 5 = 3 := rfl
    have r3 : (5 - 3) % 5 = 2 := rfl
    have r4 : (5 - 4) % 5 = 1 := rfl
    simp only [intFinSum, r0, r1, r2, r3, r4]
    omega

theorem c5FinSum_congr {f g : Nat → Cyc5} : ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_zero : ∀ k, c5FinSum (fun _ => Cyc5.zero) k = Cyc5.zero
  | 0 => rfl
  | k + 1 => by simp [c5FinSum, c5FinSum_zero k, Cyc5.add_zero]

theorem c5FinSum_add (f g : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.add (f i) (g i)) k = Cyc5.add (c5FinSum f k) (c5FinSum g k)
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_add f g k]
    cases c5FinSum f k
    cases c5FinSum g k
    cases f k
    cases g k
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.mul c (f i)) k = Cyc5.mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, Cyc5.mul_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_left c f k, Cyc5.mul_add]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.mul (f i) c) k = Cyc5.mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, Cyc5.zero_mul]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_right c f k, Cyc5.add_mul]

theorem c5FinSum_conj (f : Nat → Cyc5) : ∀ k, Cyc5.conj (c5FinSum f k) = c5FinSum (fun i => Cyc5.conj (f i)) k
  | 0 => by simp [c5FinSum, Cyc5.conj, Cyc5.zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [Cyc5.conj_add, c5FinSum_conj f k]

theorem c5FinSum_tr (f : Nat → Cyc5) : ∀ k, Cyc5.tr (c5FinSum f k) = intFinSum (fun i => Cyc5.tr (f i)) k
  | 0 => by simp [c5FinSum, intFinSum, Cyc5.tr, Cyc5.zero]
  | k + 1 => by simp only [c5FinSum, intFinSum, Cyc5.tr_add, c5FinSum_tr f k]

theorem c5FinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, c5FinSum (fun i => c5FinSum (fun j => F i j) k) m = c5FinSum (fun j => c5FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c5FinSum]
    rw [c5FinSum_zero]
  | m + 1, k => by
    simp only [c5FinSum]
    rw [c5FinSum_swap F m k, c5FinSum_add (fun j => c5FinSum (fun i => F i j) m) (fun j => F m j) k]

theorem c5FinSum_indicator (g : Nat → Cyc5) (x0 : Nat) :
    ∀ M, x0 < M → c5FinSum (fun y => if y = x0 then g y else Cyc5.zero) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [c5FinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : c5FinSum (fun y => if y = M then g y else Cyc5.zero) M = Cyc5.zero := by
        calc c5FinSum (fun y => if y = M then g y else Cyc5.zero) M
            = c5FinSum (fun _ => Cyc5.zero) M := c5FinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = Cyc5.zero := c5FinSum_zero M
      simp [hz, Cyc5.zero_add]
    · simp [heq, c5FinSum_indicator g x0 M (by omega), Cyc5.add_zero]

theorem c5FinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, c5FinSum f (5 * m) = c5FinSum (fun r => c5FinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    simp only [c5FinSum]
    rw [c5FinSum_base5_split f m]
    simp only [c5FinSum, Cyc5.zero_add]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    cases c5FinSum (fun q => f (0 + 5 * q)) m
    cases c5FinSum (fun q => f (1 + 5 * q)) m
    cases c5FinSum (fun q => f (2 + 5 * q)) m
    cases c5FinSum (fun q => f (3 + 5 * q)) m
    cases c5FinSum (fun q => f (4 + 5 * q)) m
    cases f (5 * m)
    cases f (5 * m + 1)
    cases f (5 * m + 2)
    cases f (5 * m + 3)
    cases f (5 * m + 4)
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem c5FinSum_f5Add_eq :
    ∀ n (f : Nat → Cyc5) (t : Nat), c5FinSum (fun x => f (f5Add n x t)) (5 ^ n) = c5FinSum f (5 ^ n)
  | 0, f, t => by simp [c5FinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, c5FinSum_base5_split, c5FinSum_base5_split]
    have hin : ∀ r, r < 5 →
        c5FinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
        c5FinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Add (n + 1) (r + 5 * q) t) = f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
        intro q _
        simp only [f5Add]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [c5FinSum_congr (5 ^ n) hc]
      exact c5FinSum_f5Add_eq n (fun q => f ((r + t % 5) % 5 + 5 * q)) (t / 5)
    rw [c5FinSum_congr 5 hin]
    let S : Nat → Cyc5 := fun r => c5FinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change c5FinSum (fun r => S ((r + t % 5) % 5)) 5 = c5FinSum S 5
    match ht with
    | Or.inl h0 =>
      simp only [h0, Nat.add_zero]
      apply c5FinSum_congr 5
      intro r hr
      rw [Nat.mod_eq_of_lt hr]
    | Or.inr (Or.inl h1) =>
      simp only [h1, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      simp only [h4, c5FinSum, Cyc5.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4
      simp [Cyc5.add]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem chi5_sum_single_1d : ∀ d : Fin 5, c5FinSum (fun r => Cyc5.zetaPow (d.val * r)) 5 = if d.val = 0 then Cyc5.ofInt 5 else Cyc5.zero := by
  decide

theorem chi5_sum_single :
    ∀ n c, c < 5 ^ n → c5FinSum (fun x => chi5 n c x) (5 ^ n) = if c = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c5FinSum, chi5, f5Dot, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.zero_add, Cyc5.one]
  | n + 1, c, hc => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, c5FinSum_base5_split]
    have hsplit : ∀ r, r < 5 →
        c5FinSum (fun q => chi5 (n + 1) c (r + 5 * q)) (5 ^ n) =
        Cyc5.mul (Cyc5.zetaPow ((c % 5) * r)) (c5FinSum (fun q => chi5 n (c / 5) q) (5 ^ n)) := by
      intro r hr
      rw [← c5FinSum_mul_left]
      apply c5FinSum_congr (5 ^ n)
      intro q _
      unfold chi5
      simp only [f5Dot]
      have hm : (r + 5 * q) % 5 = r := by omega
      have hd : (r + 5 * q) / 5 = q := by omega
      rw [hm, hd, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]
    rw [c5FinSum_congr 5 hsplit, c5FinSum_mul_right,
        chi5_sum_single n (c / 5) (by rw [Nat.pow_succ] at hc; omega)]
    have h1d := chi5_sum_single_1d ⟨c % 5, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 5 = 0
    · by_cases hcd : c / 5 = 0
      · have hc0 : c = 0 := by omega
        simp only [hc0, ite_true, Cyc5.ofInt, Cyc5.mul]
        have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc5.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc5.zero_mul]

theorem f5_orthogonality (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    c5FinSum (fun x => Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x))) (5 ^ n) = if a = b then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
  have hc : ∀ x, x < 5 ^ n → Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) = chi5 n (f5Sub n a b) x :=
    fun x _ => (chi5_sub_left n a b x).symm
  rw [c5FinSum_congr (5 ^ n) hc, chi5_sum_single n (f5Sub n a b) (f5Add_lt n _ _)]
  by_cases hab : a = b
  · have hz : f5Sub n a b = 0 := (f5Sub_eq_zero_iff n a b ha hb).mpr hab
    rw [hz, hab]
    simp
  · have hnz : f5Sub n a b ≠ 0 := fun h0 => hab ((f5Sub_eq_zero_iff n a b ha hb).mp h0)
    simp [hab, hnz]

def hat5 (n : Nat) (g : Nat → Cyc5) (gam : Nat) : Cyc5 := c5FinSum (fun x => Cyc5.mul (g x) (chi5 n gam x)) (5 ^ n)
def hat5Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc5 := hat5 n (fun x => Cyc5.ofInt (f x)) gam
def f5Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f5Add n x h)
def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)
def L2_c5 (n : Nat) (g : Nat → Cyc5) : Int := intFinSum (fun x => Cyc5.galoisNorm (g x)) (5 ^ n)
def derivC5 (n : Nat) (g : Nat → Cyc5) (h x : Nat) : Cyc5 := Cyc5.mul (g x) (Cyc5.conj (g (f5Add n x h)))
def corrC5 (n : Nat) (g : Nat → Cyc5) (h : Nat) : Cyc5 := c5FinSum (fun x => derivC5 n g h x) (5 ^ n)
def U2_c5 (n : Nat) (g : Nat → Cyc5) : Int := intFinSum (fun h => Cyc5.galoisNorm (corrC5 n g h)) (5 ^ n)
def U3_c5 (n : Nat) (g : Nat → Cyc5) : Int := intFinSum (fun h => U2_c5 n (derivC5 n g h)) (5 ^ n)

theorem derivC5_mul (n : Nat) (f1 f2 : Nat → Cyc5) (h x : Nat) :
    derivC5 n (fun y => Cyc5.mul (f1 y) (f2 y)) h x =
      Cyc5.mul (derivC5 n f1 h x) (derivC5 n f2 h x) := by
  unfold derivC5
  rw [Cyc5.conj_mul, Cyc5.mul_four_swap]

/-- **THEOREM 3 (EXACT `U^3` QUADRATIC PHASE INVARIANCE ON `F_5^n` OVER `Z[ζ_5]`)**:
    Multiplying ANY `g : Nat → Cyc5` by ANY quadratic phase `quadChi5 n U` leaves `U3_c5` unchanged! -/
theorem f5_U3_mul_quadChi_eq (n : Nat) (g : Nat → Cyc5) (U : Nat → Nat → Nat) :
    U3_c5 n (fun x => Cyc5.mul (g x) (quadChi5 n U x)) = U3_c5 n g := by
  unfold U3_c5 U2_c5
  apply intFinSum_congr (5 ^ n)
  intro h1 _
  apply intFinSum_congr (5 ^ n)
  intro h2 _
  have hcorr_eq : corrC5 n (derivC5 n (fun x => Cyc5.mul (g x) (quadChi5 n U x)) h1) h2 =
                  Cyc5.mul (chi5 n (matVec5 n (matSym5 U) h1) h2) (corrC5 n (derivC5 n g h1) h2) := by
    unfold corrC5
    rw [← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    have hfun : derivC5 n (fun y => Cyc5.mul (g y) (quadChi5 n U y)) h1 =
                fun y => Cyc5.mul (derivC5 n g h1 y) (derivC5 n (quadChi5 n U) h1 y) := by
      funext y
      exact derivC5_mul n g (quadChi5 n U) h1 y
    rw [hfun, derivC5_mul, Cyc5.mul_comm (derivC5 n (derivC5 n g h1) h2 x)]
    congr 1
    unfold derivC5
    have hd1 : Cyc5.mul (quadChi5 n U x) (Cyc5.conj (quadChi5 n U (f5Add n x h1))) =
               Cyc5.conj (Cyc5.mul (quadChi5 n U h1) (chi5 n (matVec5 n (matSym5 U) h1) x)) := by
      rw [← quadChi5_deriv n U x h1, Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_comm]
    have hd2 : Cyc5.conj (Cyc5.mul (quadChi5 n U (f5Add n x h2)) (Cyc5.conj (quadChi5 n U (f5Add n (f5Add n x h2) h1)))) =
               Cyc5.mul (quadChi5 n U h1) (chi5 n (matVec5 n (matSym5 U) h1) (f5Add n x h2)) := by
      rw [Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_comm]
      exact quadChi5_deriv n U (f5Add n x h2) h1
    rw [hd1, hd2, Cyc5.conj_mul, chi5_add_right,
        Cyc5.mul_four_swap (Cyc5.conj (quadChi5 n U h1)) (Cyc5.conj (chi5 n (matVec5 n (matSym5 U) h1) x))
            (quadChi5 n U h1) (Cyc5.mul (chi5 n (matVec5 n (matSym5 U) h1) x) (chi5 n (matVec5 n (matSym5 U) h1) h2)),
        Cyc5.mul_comm (Cyc5.conj (quadChi5 n U h1)), quadChi5_mul_conj, Cyc5.one_mul,
        ← Cyc5.mul_assoc, Cyc5.mul_comm (Cyc5.conj (chi5 n (matVec5 n (matSym5 U) h1) x)),
        chi5_mul_conj, Cyc5.one_mul]
  rw [hcorr_eq]
  exact Cyc5.galoisNorm_mul_zetaPow _ _

theorem f5_inversion (n x : Nat) (g : Nat → Cyc5) (hx : x < 5 ^ n) :
    c5FinSum (fun gam => Cyc5.mul (hat5 n g gam) (Cyc5.conj (chi5 n gam x))) (5 ^ n) = Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (g x) := by
  unfold hat5
  have h1 : ∀ gam, gam < 5 ^ n →
      Cyc5.mul (c5FinSum (fun y => Cyc5.mul (g y) (chi5 n gam y)) (5 ^ n)) (Cyc5.conj (chi5 n gam x)) =
      c5FinSum (fun y => Cyc5.mul (g y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) := by
    intro gam _
    rw [← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro y _
    rw [chi5_comm n gam y, chi5_comm n gam x, Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ y, y < 5 ^ n → c5FinSum (fun gam => Cyc5.mul (g y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) =
      if y = x then Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (g y) else Cyc5.zero := by
    intro y hy
    rw [c5FinSum_mul_left, f5_orthogonality n y x hy hx]
    split
    · exact Cyc5.mul_comm _ _
    · exact Cyc5.mul_zero _
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_indicator (fun y => Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (g y)) x (5 ^ n) hx]

theorem f5_parseval_c5 (n : Nat) (g : Nat → Cyc5) :
    intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) =
      (5 ^ n : Int) * intFinSum (fun x => Cyc5.galoisNorm (g x)) (5 ^ n) := by
  have hpl : c5FinSum (fun gam => Cyc5.mul (hat5 n g gam) (Cyc5.conj (hat5 n g gam))) (5 ^ n) =
             Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (c5FinSum (fun x => Cyc5.mul (g x) (Cyc5.conj (g x))) (5 ^ n)) := by
    have h1 : ∀ gam, gam < 5 ^ n →
        Cyc5.mul (hat5 n g gam) (Cyc5.conj (hat5 n g gam)) =
        c5FinSum (fun x => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n g gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) := by
      intro gam _
      unfold hat5
      rw [c5FinSum_conj, ← c5FinSum_mul_left]
      apply c5FinSum_congr (5 ^ n)
      intro x _
      rw [Cyc5.conj_mul, ← Cyc5.mul_assoc,
          Cyc5.mul_comm (c5FinSum (fun x => Cyc5.mul (g x) (chi5 n gam x)) (5 ^ n)) (Cyc5.conj (g x)),
          Cyc5.mul_assoc]
    rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
    have h2 : ∀ x, x < 5 ^ n →
        c5FinSum (fun gam => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n g gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) =
        Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.mul (g x) (Cyc5.conj (g x))) := by
      intro x hx
      rw [c5FinSum_mul_left, f5_inversion n x g hx, Cyc5.mul_comm (Cyc5.conj (g x)), Cyc5.mul_assoc]
    rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_left]
  have htr := congrArg Cyc5.tr hpl
  have htr_sc : ∀ (c : Int) (z : Cyc5), Cyc5.tr (Cyc5.mul (Cyc5.ofInt c) z) = c * Cyc5.tr z := by
    intro c z
    cases z
    simp [Cyc5.ofInt, Cyc5.mul, Cyc5.tr]
    grind
  rw [c5FinSum_tr, htr_sc, c5FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc5.tr (Cyc5.mul (hat5 n g gam) (Cyc5.conj (hat5 n g gam)))) (5 ^ n) =
            2 * intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro gam _
    exact Cyc5.tr_mul_conj_eq_2gnorm _
  have hr : intFinSum (fun x => Cyc5.tr (Cyc5.mul (g x) (Cyc5.conj (g x)))) (5 ^ n) =
            2 * intFinSum (fun x => Cyc5.galoisNorm (g x)) (5 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro x _
    exact Cyc5.tr_mul_conj_eq_2gnorm _
  rw [hl, hr] at htr
  have hre : (5 ^ n : Int) * (2 * intFinSum (fun x => Cyc5.galoisNorm (g x)) (5 ^ n)) =
             2 * ((5 ^ n : Int) * intFinSum (fun x => Cyc5.galoisNorm (g x)) (5 ^ n)) := by grind
  rw [hre] at htr
  omega

/-! #### 4.1 Forensic Refutation of Defective Raw `f5_corrC5_hat` & Exact Correction -/

/-- **DEFECT REFUTATION (ORIGINAL `f5_corrC5_hat` IS FALSE FOR GENERAL `Cyc5`-VALUED `g`)**:
    The raw draft asserted `hat5 n (corrC5 n g) gam = mul (hat5 n g gam) (conj (hat5 n g gam))`
    for all `n, gam, g` and stopped at an unfinished placeholder. At `n = 1`, `gam = 1`, and
    `g x = chi5 1 1 x`, the LHS evaluates to `Cyc5.ofInt 25` while the RHS evaluates to `Cyc5.zero`. -/
theorem defect_f5_corrC5_hat_original_refuted :
    ¬ (∀ (n gam : Nat) (g : Nat → Cyc5),
        hat5 n (corrC5 n g) gam = Cyc5.mul (hat5 n g gam) (Cyc5.conj (hat5 n g gam))) := by
  intro hall
  have hbad := hall 1 1 (fun x => chi5 1 1 x)
  have hlhs : hat5 1 (corrC5 1 (fun x => chi5 1 1 x)) 1 = Cyc5.ofInt 25 := by decide
  have hrhs : Cyc5.mul (hat5 1 (fun x => chi5 1 1 x) 1)
                       (Cyc5.conj (hat5 1 (fun x => chi5 1 1 x) 1)) = Cyc5.zero := by decide
  rw [hlhs, hrhs] at hbad
  exact (by decide : Cyc5.ofInt 25 ≠ Cyc5.zero) hbad

/-- **HONESTLY CORRECTED AUTOCORRELATION TRANSFORM OVER `Z[ζ_5]`**:
    With `corrC5 n g h = ∑_x g(x) conj(g(x + h))`, the Fourier transform at `γ` is
    `|ĝ(-γ)|^2 = hat5 n g (f5Neg n gam) * conj (hat5 n g (f5Neg n gam))`. -/
theorem f5_corrC5_hat_corrected (n gam : Nat) (g : Nat → Cyc5) :
    hat5 n (corrC5 n g) gam =
      Cyc5.mul (hat5 n g (f5Neg n gam)) (Cyc5.conj (hat5 n g (f5Neg n gam))) := by
  unfold hat5 corrC5 derivC5
  have hsplit : ∀ x h : Nat,
      chi5 n gam h = Cyc5.mul (chi5 n (f5Neg n gam) x) (Cyc5.conj (chi5 n (f5Neg n gam) (f5Add n x h))) := by
    intro x h
    rw [chi5_add_right, Cyc5.conj_mul, ← Cyc5.mul_assoc, chi5_mul_conj, Cyc5.one_mul,
        chi5_conj, chi5_neg_neg]
  have h1 : ∀ h, h < 5 ^ n →
      Cyc5.mul (c5FinSum (fun x => Cyc5.mul (g x) (Cyc5.conj (g (f5Add n x h)))) (5 ^ n)) (chi5 n gam h) =
      c5FinSum (fun x =>
        Cyc5.mul (Cyc5.mul (g x) (chi5 n (f5Neg n gam) x))
                 (Cyc5.conj (Cyc5.mul (g (f5Add n x h)) (chi5 n (f5Neg n gam) (f5Add n x h))))) (5 ^ n) := by
    intro h _
    rw [← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    rw [hsplit x h, Cyc5.conj_mul]
    exact Cyc5.mul_four_swap (g x) (Cyc5.conj (g (f5Add n x h)))
              (chi5 n (f5Neg n gam) x) (Cyc5.conj (chi5 n (f5Neg n gam) (f5Add n x h)))
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun h =>
        Cyc5.mul (Cyc5.mul (g x) (chi5 n (f5Neg n gam) x))
                 (Cyc5.conj (Cyc5.mul (g (f5Add n x h)) (chi5 n (f5Neg n gam) (f5Add n x h))))) (5 ^ n) =
      Cyc5.mul (Cyc5.mul (g x) (chi5 n (f5Neg n gam) x))
               (Cyc5.conj (c5FinSum (fun y => Cyc5.mul (g y) (chi5 n (f5Neg n gam) y)) (5 ^ n))) := by
    intro x _
    rw [c5FinSum_mul_left]
    congr 1
    have hcomm : ∀ h, h < 5 ^ n →
        Cyc5.conj (Cyc5.mul (g (f5Add n x h)) (chi5 n (f5Neg n gam) (f5Add n x h))) =
        Cyc5.conj (Cyc5.mul (g (f5Add n h x)) (chi5 n (f5Neg n gam) (f5Add n h x))) := by
      intro h _
      rw [f5Add_comm n x h]
    rw [c5FinSum_congr (5 ^ n) hcomm,
        c5FinSum_f5Add_eq n (fun y => Cyc5.conj (Cyc5.mul (g y) (chi5 n (f5Neg n gam) y))) x,
        ← c5FinSum_conj]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_right]

/-- For integer-valued functions `g = Cyc5.ofInt ∘ f`, Hermitian symmetry `hat5Int n f (-γ) = conj (hat5Int n f γ)`
    restores the sign-free autocorrelation identity. -/
theorem f5_corrC5_hat_ofInt (n gam : Nat) (f : Nat → Int) :
    hat5 n (corrC5 n (fun x => Cyc5.ofInt (f x))) gam =
      Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam)) := by
  rw [f5_corrC5_hat_corrected]
  have hsym : hat5 n (fun x => Cyc5.ofInt (f x)) (f5Neg n gam) = Cyc5.conj (hat5Int n f gam) := by
    unfold hat5Int hat5
    rw [c5FinSum_conj]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    rw [Cyc5.conj_mul, Cyc5.conj_ofInt, chi5_neg_left]
  rw [hsym, Cyc5.conj_conj, Cyc5.mul_comm]

/-! #### 4.2 Exact `Cyc5` `U^2` Inverse Theorem & Characteristic-5 Symmetry-to-Quadratic Lift -/

/-- Exact `U^2`-to-Galois-`ℓ^4` identity for arbitrary `Cyc5`-valued functions on `F_5^n`. -/
theorem f5_U2_c5_eq_galois_l4 (n : Nat) (g : Nat → Cyc5) :
    (5 ^ n : Int) * U2_c5 n g =
      intFinSum (fun gam => Cyc5.galoisNorm (Cyc5.mul (hat5 n g gam) (hat5 n g gam))) (5 ^ n) := by
  unfold U2_c5
  rw [← f5_parseval_c5 n (corrC5 n g)]
  have hrew : ∀ gam, gam < 5 ^ n →
      Cyc5.galoisNorm (hat5 n (corrC5 n g) gam) =
      Cyc5.galoisNorm (Cyc5.mul (hat5 n g (f5Neg n gam)) (hat5 n g (f5Neg n gam))) := by
    intro gam _
    rw [f5_corrC5_hat_corrected, Cyc5.galoisNorm_mul_conj_eq_sq]
  rw [intFinSum_congr (5 ^ n) hrew]
  exact intFinSum_f5Neg_eq n (fun gam => Cyc5.galoisNorm (Cyc5.mul (hat5 n g gam) (hat5 n g gam)))

/-- Weighted integer averaging pigeonhole: if `w i >= 0`, `0 < ∑ w i`, and
    `M <= ∑ w i * v i`, then some `i < k` satisfies `M <= (∑ w) * v i`. -/
theorem int_weighted_max_exists (w v : Nat → Int) (M : Int) (k : Nat)
    (hw : ∀ i, i < k → 0 <= w i) (hw_pos : 0 < intFinSum w k)
    (hM : M <= intFinSum (fun i => w i * v i) k) :
    ∃ i, i < k ∧ M <= intFinSum w k * v i := by
  by_cases hex : ∃ i, i < k ∧ M <= intFinSum w k * v i
  · exact hex
  · exfalso
    have hall : ∀ i, i < k → intFinSum w k * v i < M := by
      intro i hi
      by_cases hlt : intFinSum w k * v i < M
      · exact hlt
      · exfalso
        exact hex ⟨i, hi, by omega⟩
    have hstrict : ∀ m, m <= k → 0 < intFinSum w m →
        intFinSum (fun i => w i * (intFinSum w k * v i)) m < intFinSum (fun i => w i * M) m := by
      intro m
      induction m with
      | zero =>
        intro _ h0
        simp [intFinSum] at h0
      | succ j ih =>
        intro hj hpos
        simp only [intFinSum] at hpos ⊢
        have hle_j :
            intFinSum (fun i => w i * (intFinSum w k * v i)) j <= intFinSum (fun i => w i * M) j :=
          intFinSum_mono j (fun i hi =>
            Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (hall i (Nat.lt_trans hi hj)))
              (hw i (Nat.lt_trans hi hj)))
        by_cases hwj : 0 < w j
        · have hlast := Int.mul_lt_mul_of_pos_left (hall j hj) hwj
          omega
        · have hwj0 : w j = 0 := by
            have := hw j hj
            omega
          have h1 := ih (Nat.le_of_lt hj) (by omega)
          simp [hwj0]
          exact h1
    have hlt := hstrict k (Nat.le_refl k) hw_pos
    have hl : intFinSum (fun i => w i * (intFinSum w k * v i)) k =
              intFinSum w k * intFinSum (fun i => w i * v i) k := by
      rw [← intFinSum_mul_left (intFinSum w k)]
      apply intFinSum_congr k
      intro i _
      grind
    rw [hl, intFinSum_mul_right M w k] at hlt
    have hge := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt hw_pos)
    omega

/-- Exact constant-1 `U^2` inverse theorem for arbitrary `Cyc5`-valued functions on `F_5^n`:
    if `0 < L2_c5 n g` and `M <= U2_c5 n g`, then some `γ < 5^n` satisfies
    `M <= Cyc5.galoisNorm (hat5 n g γ) * L2_c5 n g`. -/
theorem f5_U2_c5_inverse_exists (n : Nat) (g : Nat → Cyc5) (M : Int)
    (hL2 : 0 < L2_c5 n g) (hM : M <= U2_c5 n g) :
    ∃ gam, gam < 5 ^ n ∧ M <= Cyc5.galoisNorm (hat5 n g gam) * L2_c5 n g := by
  have h5_pos : ∀ k : Nat, (0 : Int) < (5 ^ k : Int) := by
    intro k
    induction k with
    | zero => decide
    | succ j ih =>
      rw [Int.pow_succ]
      omega
  have h5n : (0 : Int) < (5 ^ n : Int) := h5_pos n
  have hparse : intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) =
                (5 ^ n : Int) * L2_c5 n g := f5_parseval_c5 n g
  have hw_pos : 0 < intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h5n hL2
  have hM2 : (5 ^ n : Int) * M <=
             intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam) * Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hM (Int.le_of_lt h5n)
    rw [f5_U2_c5_eq_galois_l4 n g] at h1
    have h2 : intFinSum (fun gam => Cyc5.galoisNorm (Cyc5.mul (hat5 n g gam) (hat5 n g gam))) (5 ^ n) <=
              intFinSum (fun gam => Cyc5.galoisNorm (hat5 n g gam) * Cyc5.galoisNorm (hat5 n g gam)) (5 ^ n) :=
      intFinSum_mono (5 ^ n) (fun gam _ => Cyc5.galoisNorm_mul_self_le (hat5 n g gam))
    exact Int.le_trans h1 h2
  match int_weighted_max_exists
          (fun gam => Cyc5.galoisNorm (hat5 n g gam))
          (fun gam => Cyc5.galoisNorm (hat5 n g gam))
          ((5 ^ n : Int) * M) (5 ^ n)
          (fun gam _ => Cyc5.galoisNorm_nonneg _) hw_pos hM2 with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    refine ⟨gam, hgam, ?_⟩
    have hre : (5 ^ n : Int) * L2_c5 n g * Cyc5.galoisNorm (hat5 n g gam) =
               (5 ^ n : Int) * (Cyc5.galoisNorm (hat5 n g gam) * L2_c5 n g) := by grind
    rw [hre] at hineq
    by_cases hle : M <= Cyc5.galoisNorm (hat5 n g gam) * L2_c5 n g
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left
        (by omega : Cyc5.galoisNorm (hat5 n g gam) * L2_c5 n g < M) h5n
      omega

/-- **EXACT SYMMETRY-TO-`U^2` REDUCTION ON `F_5^n`**:
    For EVERY symmetric matrix `S` over `F_5` (`∀ i j, S i j % 5 = S j i % 5`), demodulating `g`
    by `conj (quadChi5 n (matScale3 S))` converts the total derivative Fourier mass along `h ↦ S h`
    identically into `U2_c5`. -/
theorem f5_symm_linear_to_U2_c5 (n : Nat) (g : Nat → Cyc5) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 5 = S j i % 5) :
    U2_c5 n (fun x => Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))) =
      intFinSum (fun h => Cyc5.galoisNorm (hat5 n (derivC5 n g h) (matVec5 n S h))) (5 ^ n) := by
  unfold U2_c5
  apply intFinSum_congr (5 ^ n)
  intro h _
  have hcorr : corrC5 n (fun x => Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))) h =
               Cyc5.mul (quadChi5 n (matScale3 S) h) (hat5 n (derivC5 n g h) (matVec5 n S h)) := by
    unfold corrC5 hat5
    rw [← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    unfold derivC5
    rw [Cyc5.conj_mul, Cyc5.conj_conj]
    rw [Cyc5.mul_four_swap (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))
            (Cyc5.conj (g (f5Add n x h))) (quadChi5 n (matScale3 S) (f5Add n x h)),
        Cyc5.mul_comm (Cyc5.conj (quadChi5 n (matScale3 S) x)),
        quadChi5_deriv_of_symm n S hsym x h,
        Cyc5.mul_comm (Cyc5.mul (g x) (Cyc5.conj (g (f5Add n x h)))),
        Cyc5.mul_assoc,
        Cyc5.mul_comm (chi5 n (matVec5 n S h) x)]
  rw [hcorr]
  exact Cyc5.galoisNorm_mul_zetaPow _ _

/-- **MAIN M03 SYMMETRY-TO-QUADRATIC-CORRELATION THEOREM ON `F_5^n` OVER `Z[ζ_5]`**:
    If `0 < L2_c5 n g` and a symmetric matrix `S` over `F_5` captures total derivative Fourier mass
    `M <= ∑_{h < 5^n} galoisNorm (hat5 n (derivC5 n g h) (S h))`, then there exists a linear frequency
    `γ < 5^n` such that `g` correlates with the classical quadratic+linear phase
    `quadChi5 n (matScale3 S) * conj (chi5 n γ)` with exact constant 1 and zero non-classical obstruction:
      `M <= Cyc5.galoisNorm (hat5 n (fun x => g x * conj (quadChi5 n (matScale3 S) x)) γ) * L2_c5 n g`. -/
theorem f5_symm_linear_to_quad_corr (n : Nat) (g : Nat → Cyc5) (S : Nat → Nat → Nat) (M : Int)
    (hsym : ∀ i j, S i j % 5 = S j i % 5)
    (hL2 : 0 < L2_c5 n g)
    (hM : M <= intFinSum (fun h => Cyc5.galoisNorm (hat5 n (derivC5 n g h) (matVec5 n S h))) (5 ^ n)) :
    ∃ gam, gam < 5 ^ n ∧
      M <= Cyc5.galoisNorm (hat5 n (fun x => Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))) gam) *
           L2_c5 n g := by
  let g' : Nat → Cyc5 := fun x => Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))
  have hL2_eq : L2_c5 n g' = L2_c5 n g := by
    unfold L2_c5
    apply intFinSum_congr (5 ^ n)
    intro x _
    change Cyc5.galoisNorm (Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x))) = Cyc5.galoisNorm (g x)
    unfold quadChi5 chi5
    rw [Cyc5.mul_comm, Cyc5.zetaPow_conj, Cyc5.galoisNorm_mul_zetaPow]
  have hL2' : 0 < L2_c5 n g' := by
    rw [hL2_eq]
    exact hL2
  have hM' : M <= U2_c5 n g' := by
    change M <= U2_c5 n (fun x => Cyc5.mul (g x) (Cyc5.conj (quadChi5 n (matScale3 S) x)))
    rw [f5_symm_linear_to_U2_c5 n g S hsym]
    exact hM
  match f5_U2_c5_inverse_exists n g' M hL2' hM' with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hL2_eq] at hineq
    exact ⟨gam, hgam, hineq⟩

/-- General nonvacuity witness for `f5_U2_c5_inverse_exists`: for every dimension `n`,
    the constant-`one` function satisfies `0 < L2_c5 n g` and `0 < M <= U2_c5 n g`
    at the exact maximal value `M = 2 * (5^n)^3`. -/
theorem nonvacuity_f5_U2_c5_inverse (n : Nat) :
    ∃ (g : Nat → Cyc5) (M : Int), 0 < L2_c5 n g ∧ 0 < M ∧ M <= U2_c5 n g := by
  have hint_const : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
    intro c k
    induction k with
    | zero => simp [intFinSum]
    | succ j ih =>
      simp only [intFinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hcast]
      grind
  have hc5_one : ∀ k : Nat, c5FinSum (fun _ => Cyc5.one) k = Cyc5.ofInt (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [c5FinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      simp [Cyc5.add, Cyc5.ofInt, Cyc5.one, hcast]
  have h5_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (n := n) (by omega : 0 < 5))
  let N : Int := ((5 ^ n : Nat) : Int)
  refine ⟨fun _ => Cyc5.one, 2 * N * N * N, ?_, ?_, ?_⟩
  · unfold L2_c5
    have h1 : intFinSum (fun _ => Cyc5.galoisNorm Cyc5.one) (5 ^ n) =
              intFinSum (fun _ => (2 : Int)) (5 ^ n) :=
      intFinSum_congr (5 ^ n) (fun _ _ => by decide)
    rw [h1, hint_const]
    omega
  · have hN2 : 0 < N * N := Int.mul_pos h5_pos h5_pos
    have hN3 : 0 < N * N * N := Int.mul_pos hN2 h5_pos
    have hre : 2 * N * N * N = 2 * (N * N * N) := by grind
    omega
  · unfold U2_c5
    have hcorr : ∀ h, h < 5 ^ n →
        Cyc5.galoisNorm (corrC5 n (fun _ => Cyc5.one) h) = 2 * (N * N) := by
      intro h _
      unfold corrC5 derivC5
      have hd : ∀ x, x < 5 ^ n → Cyc5.mul Cyc5.one (Cyc5.conj Cyc5.one) = Cyc5.one :=
        fun _ _ => by decide
      rw [c5FinSum_congr (5 ^ n) hd, hc5_one (5 ^ n), Cyc5.galoisNorm_ofInt]
    rw [intFinSum_congr (5 ^ n) hcorr, hint_const]
    have hre : ((5 ^ n : Nat) : Int) * (2 * (N * N)) = 2 * N * N * N := by
      dsimp only [N]
      grind
    rw [hre]
    exact Int.le_refl _

/-- General nonvacuity witness for `f5_symm_linear_to_quad_corr`: for EVERY dimension `n`
    and EVERY symmetric matrix `S` over `F_5`, the classical quadratic phase
    `g := quadChi5 n (matScale3 S)` satisfies all hypotheses at the exact maximal mass
    `M = 2 * (5^n)^3`. -/
theorem nonvacuity_f5_symm_quad_corr (n : Nat) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 5 = S j i % 5) :
    ∃ (g : Nat → Cyc5) (M : Int),
      0 < L2_c5 n g ∧ 0 < M ∧
      M <= intFinSum (fun h => Cyc5.galoisNorm (hat5 n (derivC5 n g h) (matVec5 n S h))) (5 ^ n) := by
  have hint_const : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
    intro c k
    induction k with
    | zero => simp [intFinSum]
    | succ j ih =>
      simp only [intFinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hcast]
      grind
  have hc5_one : ∀ k : Nat, c5FinSum (fun _ => Cyc5.one) k = Cyc5.ofInt (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [c5FinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      simp [Cyc5.add, Cyc5.ofInt, Cyc5.one, hcast]
  have h5_pos : (0 : Int) < ((5 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (n := n) (by omega : 0 < 5))
  let N : Int := ((5 ^ n : Nat) : Int)
  let q : Nat → Cyc5 := quadChi5 n (matScale3 S)
  refine ⟨q, 2 * N * N * N, ?_, ?_, ?_⟩
  · unfold L2_c5
    have hgn : ∀ x, x < 5 ^ n → Cyc5.galoisNorm (q x) = 2 := by
      intro x _
      show Cyc5.galoisNorm (quadChi5 n (matScale3 S) x) = 2
      unfold quadChi5 chi5
      rw [← Cyc5.mul_one (Cyc5.zetaPow _), Cyc5.galoisNorm_mul_zetaPow]
      decide
    rw [intFinSum_congr (5 ^ n) hgn, hint_const]
    omega
  · have hN2 : 0 < N * N := Int.mul_pos h5_pos h5_pos
    have hN3 : 0 < N * N * N := Int.mul_pos hN2 h5_pos
    have hre : 2 * N * N * N = 2 * (N * N * N) := by grind
    omega
  · rw [← f5_symm_linear_to_U2_c5 n q S hsym]
    have hq_one : ∀ x, Cyc5.mul (q x) (Cyc5.conj (quadChi5 n (matScale3 S) x)) = Cyc5.one :=
      fun x => quadChi5_mul_conj n (matScale3 S) x
    unfold U2_c5
    have hcorr : ∀ h, h < 5 ^ n →
        Cyc5.galoisNorm (corrC5 n (fun x => Cyc5.mul (q x) (Cyc5.conj (quadChi5 n (matScale3 S) x))) h) =
        2 * (N * N) := by
      intro h _
      unfold corrC5 derivC5
      have hd : ∀ x, x < 5 ^ n →
          Cyc5.mul (Cyc5.mul (q x) (Cyc5.conj (quadChi5 n (matScale3 S) x)))
                   (Cyc5.conj (Cyc5.mul (q (f5Add n x h)) (Cyc5.conj (quadChi5 n (matScale3 S) (f5Add n x h))))) =
          Cyc5.one := by
        intro x _
        rw [hq_one x, hq_one (f5Add n x h)]
        decide
      rw [c5FinSum_congr (5 ^ n) hd, hc5_one (5 ^ n), Cyc5.galoisNorm_ofInt]
    rw [intFinSum_congr (5 ^ n) hcorr, hint_const]
    have hre : ((5 ^ n : Nat) : Int) * (2 * (N * N)) = 2 * N * N * N := by
      dsimp only [N]
      grind
    rw [hre]
    exact Int.le_refl _

end Erdos142.F5LinearSymmetry
