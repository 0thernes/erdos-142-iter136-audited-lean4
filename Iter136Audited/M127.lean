set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M127 — 2D Four-Step Almost-Periods, `H`-Smoothing `L^2` Approximation, and Hot-Coset Mass Transfer on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_2D_AlmostPeriod_MassTransferCore.lean`
- **Namespace:** `Erdos142.M03_2D_AlmostPeriodMassTransfer`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves any open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to ten proof-script and tactic-parsing compatibility errors:
1. `intFinSum_swap` (`0, k` case): `simp only [intFinSum]` reduced the inner zero-length
   sum to `0`, preventing `rw [ihr]` from matching (repaired via `rw [intFinSum_zero]`).
2. `intFinSum_base5_split`: inline `;` chaining after `have he : ... := by omega` placed
   subsequent tactics inside the closed `by omega` block.
3. `int_sq_nonneg`: inline `; omega` after `have h2 := by simp [...]`.
4. `int_cs_2d`: `match Int.le_total 1 S` placed `S = 1` in the `Or.inr` branch where
   `1 ≤ -S` is false (repaired to `match Int.le_total 0 S`), plus missing `change S * S ≤ A * B`
   before `rw [hS0, hB0]` and inline `;` chaining after `by grind` / `by omega`.
5. `f5Add_zero_right`: base case `n = 0` did not unfold `f5Add 0 x 0` before `omega`.
6. `f5Add_assoc`: `unfold f5Add` unfolded only the outer call while leaving inner
   `f5Add (n + 1)` terms un-unfolded (repaired with one-step `f5Add_succ` rewrites).
7. `f5Add_neg_self`: redundant `; simp` after `rw [h0]` had already closed `0 + 5 * 0 = 0`.
8. `intFinSum_f5_translate` and `intFinSum_f5_neg`: `unfold f5Add` / `unfold f5Neg`
   unfolded recursive `n`-step calls into raw `match` expressions (repaired with
   one-step `f5Add_succ` / `f5Neg_succ` rewrites).
9. `L2_defect2D_add`: `rw [intFinSum_congr ...]` matched the left-hand side of `hm`
   instead of its right-hand side (repaired by factoring `hrhs` explicitly).
10. `m03_2d_almost_period_hot_coset_W_extraction`: inline `;` chaining after `by omega`
    and inside `by_cases` term-mode lambdas in the finite-maximum extraction helper.

No mathematical defects were found in any of the 26 original theorem statements. All 26
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by two supplementary non-vacuity witnesses for the
conditional hot-coset extraction theorem (`nonvacuity_m03_2d_hot_coset_strict_almost_period_f5`
with strictly positive smoothing error on `F_5 × F_5`, and `nonvacuity_m03_2d_hot_coset_all_n`
on the diagonal subgroup of `F_5^n × F_5^n` for every dimension `n : Nat`).

**Exact formal boundary:** This module machine-checks (1) finite sums over `Int`, 2D
integer Cauchy–Schwarz, base-5 splitting, and `F_5^n` group arithmetic with translation
and negation invariance; (2) the exact 4-step `2P - 2P` almost-period `L^2`-defect bound
`m03_2d_fourfold_almost_period_defect`; (3) the exact `H`-smoothing `L^2` approximation
inequality `m03_2d_subgroup_H_smoothing_L2_error`; (4) the exact coset-mass adjoint
identity `m03_2d_subgroup_coset_adjoint_identity` for any symmetric indicator `H = -H`;
and (5) the conditional hot-coset `W`-mass extraction `m03_2d_almost_period_hot_coset_W_extraction`
with joint satisfiability witnesses. It does not construct Croot–Sisask almost-period
sets, Bogolyubov–Ruzsa subspaces, or inverse `U^3` bounds, and does not resolve
Erdős Problem #142, which remains open.
-/

namespace Erdos142.M03_2D_AlmostPeriodMassTransfer

/-! ### Part 1: Finite Sums over `Int`, 2D Cauchy–Schwarz & `F_5^n` Group Arithmetic -/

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
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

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
    have h1 := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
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
      have hneg := Int.mul_neg_of_pos_of_neg hBpos (by omega : A * B - S * S < 0)
      omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

private theorem f5Add_succ (n x y : Nat) :
    f5Add (n + 1) x y = (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) := rfl

private theorem f5Neg_succ (n x : Nat) :
    f5Neg (n + 1) x = (5 - x % 5) % 5 + 5 * f5Neg n (x / 5) := rfl

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    rw [f5Add_succ, Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    rw [f5Neg_succ, Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [f5Add]
    simp only [Nat.pow_zero] at hx
    omega
  | n + 1, x, hx => by
    rw [f5Add_succ]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [f5Add_succ, f5Add_succ, Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    have hm1 : f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
      rw [f5Add_succ, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
      rw [f5Add_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : f5Add (n + 1) y z % 5 = (y % 5 + z % 5) % 5 := by
      rw [f5Add_succ, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : f5Add (n + 1) y z / 5 = f5Add n (y / 5) (z / 5) := by
      rw [f5Add_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_succ n (f5Add (n + 1) x y) z, f5Add_succ n x (f5Add (n + 1) y z),
        hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    rw [f5Add_succ, f5Neg_succ]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod,
        Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem f5Neg_neg (n a : Nat) (ha : a < 5 ^ n) : f5Neg n (f5Neg n a) = a := by
  have h1 : f5Add n (f5Neg n (f5Neg n a)) (f5Add n (f5Neg n a) a) = f5Neg n (f5Neg n a) := by
    rw [f5Add_comm n (f5Neg n a) a, f5Add_neg_self, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n (f5Neg n a)), f5Add_neg_self, f5Add_comm, f5Add_zero_right n a ha] at h1
  exact h1.symm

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
        rw [f5Add_succ]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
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
        rw [f5Neg_succ]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_neg (fun u => f ((5 - r) % 5 + 5 * u)) n
    rw [intFinSum_congr 5 hstep]
    simp [intFinSum]
    omega

/-! ### Part 2: THEOREMS 1–4 — 4-STEP ALMOST-PERIODS, `H`-SMOOTHING & COSET MASS TRANSFER -/

def L2_defect2D (n : Nat) (F : Nat → Nat → Int) (t1 t2 : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun y =>
    (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) (5 ^ n)) (5 ^ n)

def card2D (n : Nat) (H : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then 1 else 0) (5 ^ n)) (5 ^ n)

def smoothH (n : Nat) (H : Nat → Nat → Bool) (F : Nat → Nat → Int) (x y : Nat) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then F (f5Add n x h) (f5Add n y g) else 0) (5 ^ n)) (5 ^ n)

def inner2D (n : Nat) (A B : Nat → Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun y => A x y * B x y) (5 ^ n)) (5 ^ n)

theorem L2_defect2D_neg (n : Nat) (F : Nat → Nat → Int) (t1 t2 : Nat) :
    L2_defect2D n F (f5Neg n t1) (f5Neg n t2) = L2_defect2D n F t1 t2 := by
  unfold L2_defect2D
  rw [← intFinSum_f5_translate (fun x => intFinSum (fun y =>
        (F (f5Add n x (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F x y) *
        (F (f5Add n x (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F x y)) (5 ^ n)) n t1]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  rw [← intFinSum_f5_translate (fun y =>
        (F (f5Add n (f5Add n x t1) (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F (f5Add n x t1) y) *
        (F (f5Add n (f5Add n x t1) (f5Neg n t1)) (f5Add n y (f5Neg n t2)) - F (f5Add n x t1) y)) n t2]
  apply intFinSum_congr (5 ^ n)
  intro y hy
  have ex : f5Add n (f5Add n x t1) (f5Neg n t1) = x := by
    rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]
  have ey : f5Add n (f5Add n y t2) (f5Neg n t2) = y := by
    rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n y hy]
  rw [ex, ey]
  grind

theorem L2_defect2D_add (n : Nat) (F : Nat → Nat → Int) (t1 t2 u1 u2 : Nat) :
    L2_defect2D n F (f5Add n t1 u1) (f5Add n t2 u2) <=
    2 * (L2_defect2D n F t1 t2 + L2_defect2D n F u1 u2) := by
  unfold L2_defect2D
  have h2sq : ∀ a b : Int, (a + b) * (a + b) <= 2 * (a * a + b * b) := fun a b => by
    have hnn := int_sq_nonneg (a - b)
    grind
  have hpt : ∀ x y,
      (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) *
      (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) <=
      2 * ((F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
           (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) +
           (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) := by
    intro x y
    rw [← f5Add_assoc n x t1 u1, ← f5Add_assoc n y t2 u2]
    have h := h2sq (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))
                   (F (f5Add n x t1) (f5Add n y t2) - F x y)
    grind
  have hm := intFinSum_mono (5 ^ n) (fun x _ => intFinSum_mono (5 ^ n) (fun y _ => hpt x y))
  have hrhs :
      intFinSum (fun x => intFinSum (fun y =>
        2 * ((F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
             (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) +
             (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y))) (5 ^ n)) (5 ^ n) =
      2 * (intFinSum (fun x => intFinSum (fun y =>
             (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
             (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))) (5 ^ n)) (5 ^ n) +
           intFinSum (fun x => intFinSum (fun y =>
             (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) (5 ^ n)) (5 ^ n)) := by
    rw [intFinSum_congr (5 ^ n) (fun x _ => by rw [intFinSum_mul_left, intFinSum_add]),
        intFinSum_mul_left, intFinSum_add]
  have htr :
      intFinSum (fun x => intFinSum (fun y =>
        (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
        (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x => intFinSum (fun y =>
        (F (f5Add n x u1) (f5Add n y u2) - F x y) * (F (f5Add n x u1) (f5Add n y u2) - F x y)) (5 ^ n)) (5 ^ n) := by
    rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_f5_translate (fun y' =>
          (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y') *
          (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y')) n t2)]
    exact intFinSum_f5_translate (fun x' => intFinSum (fun y' =>
      (F (f5Add n x' u1) (f5Add n y' u2) - F x' y') * (F (f5Add n x' u1) (f5Add n y' u2) - F x' y')) (5 ^ n)) n t1
  rw [hrhs, htr] at hm
  omega

/-- **MAIN THEOREM 1 (EXACT 4-STEP `2P - 2P` ALMOST-PERIOD DEFECT BOUND)**:
    For EVERY `F : F_5^n × F_5^n → Int` and ANY four 2D shifts `(a1, a2), (b1, b2), (c1, c2), (d1, d2)`:
    `L2_defect2D n F (a1 + b1 - c1 - d1) (a2 + b2 - c2 - d2) <= 4 * (d(a) + d(b) + d(c) + d(d))`. -/
theorem m03_2d_fourfold_almost_period_defect (n : Nat) (F : Nat → Nat → Int)
    (a1 a2 b1 b2 c1 c2 d1 d2 : Nat) :
    L2_defect2D n F (f5Add n (f5Add n a1 b1) (f5Add n (f5Neg n c1) (f5Neg n d1)))
                    (f5Add n (f5Add n a2 b2) (f5Add n (f5Neg n c2) (f5Neg n d2))) <=
    4 * (L2_defect2D n F a1 a2 + L2_defect2D n F b1 b2 + L2_defect2D n F c1 c2 + L2_defect2D n F d1 d2) := by
  have h1 := L2_defect2D_add n F (f5Add n a1 b1) (f5Add n a2 b2) (f5Add n (f5Neg n c1) (f5Neg n d1)) (f5Add n (f5Neg n c2) (f5Neg n d2))
  have h2 := L2_defect2D_add n F a1 a2 b1 b2
  have h3 := L2_defect2D_add n F (f5Neg n c1) (f5Neg n c2) (f5Neg n d1) (f5Neg n d2)
  rw [L2_defect2D_neg n F c1 c2, L2_defect2D_neg n F d1 d2] at h3
  omega

/-- **MAIN THEOREM 2 (EXACT `H`-SMOOTHING `L^2` APPROXIMATION THEOREM ON `F_5^n × F_5^n`)**:
    For EVERY 2D indicator `H : Nat → Nat → Bool` and ANY `F : F_5^n × F_5^n → Int`:
    `∑_{x, y} (|H| * F(x, y) - smoothH n H F x y)^2 <= |H| * ∑_{(h, g) ∈ H} L2_defect2D n F h g`. -/
theorem m03_2d_subgroup_H_smoothing_L2_error (n : Nat) (H : Nat → Nat → Bool) (F : Nat → Nat → Int) :
    intFinSum (fun x => intFinSum (fun y =>
      (card2D n H * F x y - smoothH n H F x y) * (card2D n H * F x y - smoothH n H F x y)) (5 ^ n)) (5 ^ n) <=
    card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) := by
  have hpt : ∀ x y,
      (card2D n H * F x y - smoothH n H F x y) * (card2D n H * F x y - smoothH n H F x y) <=
      card2D n H * intFinSum (fun h => intFinSum (fun g =>
        if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n) := by
    intro x y
    let indH : Nat → Nat → Int := fun h g => if H h g then 1 else 0
    have hdiff : smoothH n H F x y - card2D n H * F x y =
        intFinSum (fun h => intFinSum (fun g => indH h g * (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y))) (5 ^ n)) (5 ^ n) := by
      unfold smoothH card2D indH
      rw [← intFinSum_mul_right, intFinSum_congr (5 ^ n) (fun h _ => (intFinSum_mul_right (F x y) _ (5 ^ n)).symm)]
      have hsub_sum : ∀ (u v : Nat → Int) k, intFinSum u k - intFinSum v k = intFinSum (fun i => u i - v i) k := by
        intro u v k
        induction k with
        | zero => simp [intFinSum]
        | succ r ih =>
          simp only [intFinSum]
          omega
      rw [hsub_sum]
      apply intFinSum_congr (5 ^ n)
      intro h _
      rw [hsub_sum]
      apply intFinSum_congr (5 ^ n)
      intro g _
      cases H h g <;> simp
    have hcs := int_cs_2d indH (fun h g => indH h g * (F (f5Add n x h) (f5Add n y g) - F x y)) (5 ^ n) (5 ^ n)
    rw [← hdiff] at hcs
    have hA : intFinSum (fun h => intFinSum (fun g => indH h g * indH h g) (5 ^ n)) (5 ^ n) = card2D n H := by
      unfold card2D indH
      apply intFinSum_congr (5 ^ n)
      intro h _
      apply intFinSum_congr (5 ^ n)
      intro g _
      cases H h g <;> simp
    have hB : intFinSum (fun h => intFinSum (fun g =>
        (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y)) *
        (indH h g * (F (f5Add n x h) (f5Add n y g) - F x y))) (5 ^ n)) (5 ^ n) =
        intFinSum (fun h => intFinSum (fun g =>
          if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n) := by
      unfold indH
      apply intFinSum_congr (5 ^ n)
      intro h _
      apply intFinSum_congr (5 ^ n)
      intro g _
      cases H h g <;> simp
    rw [hA, hB] at hcs
    grind
  have hsum := intFinSum_mono (5 ^ n) (fun x _ => intFinSum_mono (5 ^ n) (fun y _ => hpt x y))
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left (card2D n H) _ (5 ^ n)), intFinSum_mul_left] at hsum
  have hsw : intFinSum (fun x => intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
        if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) := by
    have hsw2 : ∀ x, intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
          if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun h => intFinSum (fun g => intFinSum (fun y =>
          if H h g then (F (f5Add n x h) (f5Add n y g) - F x y) * (F (f5Add n x h) (f5Add n y g) - F x y) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro x
      rw [intFinSum_swap]
      apply intFinSum_congr (5 ^ n)
      intro h _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun x _ => hsw2 x), intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h _
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro g _
    cases H h g
    · simp [intFinSum_zero]
    · simp [L2_defect2D]
  rw [hsw] at hsum
  exact hsum

/-- **MAIN THEOREM 3 (EXACT COSET-MASS ADJOINT IDENTITY FOR ANY SYMMETRIC `H = -H`)**:
    If `∀ h g < 5^n, H (f5Neg n h) (f5Neg n g) = H h g`, then:
    `inner2D n W (smoothH n H F) = inner2D n F (smoothH n H W)`. -/
theorem m03_2d_subgroup_coset_adjoint_identity (n : Nat) (H : Nat → Nat → Bool) (W F : Nat → Nat → Int)
    (hsymH : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g) :
    inner2D n W (smoothH n H F) = inner2D n F (smoothH n H W) := by
  unfold inner2D smoothH
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_congr (5 ^ n) (fun y _ => by
    rw [← intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun h _ => (intFinSum_mul_left (W x y) _ (5 ^ n)).symm)]))]
  have hsw2 : ∀ x, intFinSum (fun y => intFinSum (fun h => intFinSum (fun g =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun g => intFinSum (fun y =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro x
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun x _ => hsw2 x), intFinSum_swap]
  have hinner : ∀ h, h < 5 ^ n →
      intFinSum (fun x => intFinSum (fun g => intFinSum (fun y =>
        W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun g => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H (f5Neg n h) (f5Neg n g) then W (f5Add n x' (f5Neg n h)) (f5Add n y' (f5Neg n g)) else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro h hh
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro g hg
    rw [← intFinSum_f5_translate (fun x => intFinSum (fun y =>
          W x y * (if H h g then F (f5Add n x h) (f5Add n y g) else 0)) (5 ^ n)) n (f5Neg n h)]
    apply intFinSum_congr (5 ^ n)
    intro x' hx'
    rw [← intFinSum_f5_translate (fun y =>
          W (f5Add n x' (f5Neg n h)) y *
          (if H h g then F (f5Add n (f5Add n x' (f5Neg n h)) h) (f5Add n y g) else 0)) n (f5Neg n g)]
    apply intFinSum_congr (5 ^ n)
    intro y' hy'
    have ex : f5Add n (f5Add n x' (f5Neg n h)) h = x' := by
      rw [f5Add_assoc, f5Add_comm n (f5Neg n h) h, f5Add_neg_self, f5Add_zero_right n x' hx']
    have ey : f5Add n (f5Add n y' (f5Neg n g)) g = y' := by
      rw [f5Add_assoc, f5Add_comm n (f5Neg n g) g, f5Add_neg_self, f5Add_zero_right n y' hy']
    rw [ex, ey, hsymH h g hh hg]
    cases H h g <;> simp <;> grind
  rw [intFinSum_congr (5 ^ n) hinner]
  rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_f5_neg (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H (f5Neg n h) g' then W (f5Add n x' (f5Neg n h)) (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) n)]
  rw [intFinSum_f5_neg (fun h' => intFinSum (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n)) n]
  have hsw_back : ∀ h', intFinSum (fun g' => intFinSum (fun x' => intFinSum (fun y' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x' => intFinSum (fun y' => intFinSum (fun g' =>
        F x' y' * (if H h' g' then W (f5Add n x' h') (f5Add n y' g') else 0)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro h'
    rw [intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x' _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun h' _ => hsw_back h'), intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro x' _
  rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro y' _
  rw [intFinSum_congr (5 ^ n) (fun h' _ => intFinSum_mul_left (F x' y') _ (5 ^ n)), intFinSum_mul_left]

/-- **MAIN THEOREM 4 (HOT `W`-MASS COSET EXTRACTION FROM 2D ALMOST-PERIODICITY)**:
    If `F >= 0`, `H = -H`, `2 * Δ <= |H| * inner2D n W F`, and the smoothing error satisfies
    `inner2D n W W * (|H| * ∑_{H} L2_defect2D n F) <= Δ * Δ` (`0 <= Δ`), then:
      (1) `Δ <= inner2D n F (smoothH n H W)`, AND
      (2) THERE EXISTS an explicit 2D coset shift `(x0, y0) < 5^n × 5^n` such that:
          `Δ <= (∑_{x, y} F x y) * ∑_{(h, g) ∈ H} W(x0 + h, y0 + g)`. -/
theorem m03_2d_almost_period_hot_coset_W_extraction (n : Nat) (H : Nat → Nat → Bool) (W F : Nat → Nat → Int) (Δ : Int)
    (hΔ_nn : 0 <= Δ)
    (hF_nn : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 <= F x y)
    (hsymH : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g)
    (hcorr : 2 * Δ <= card2D n H * inner2D n W F)
    (hsm_err : inner2D n W W * (card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n)) <= Δ * Δ) :
    Δ <= inner2D n F (smoothH n H W) ∧
    ∃ x0 y0, x0 < 5 ^ n ∧ y0 < 5 ^ n ∧
      Δ <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0 := by
  have hdiff_eq : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) =
      intFinSum (fun x => intFinSum (fun y => W x y * (card2D n H * F x y - smoothH n H F x y)) (5 ^ n)) (5 ^ n) := by
    unfold inner2D
    rw [← intFinSum_mul_left, intFinSum_congr (5 ^ n) (fun x _ => (intFinSum_mul_left (card2D n H) _ (5 ^ n)).symm)]
    have hsub_sum : ∀ (u v : Nat → Int) k, intFinSum u k - intFinSum v k = intFinSum (fun i => u i - v i) k := by
      intro u v k
      induction k with
      | zero => simp [intFinSum]
      | succ r ih =>
        simp only [intFinSum]
        omega
    rw [hsub_sum]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [hsub_sum]
    apply intFinSum_congr (5 ^ n)
    intro y _
    grind
  have hcs := int_cs_2d W (fun x y => card2D n H * F x y - smoothH n H F x y) (5 ^ n) (5 ^ n)
  rw [← hdiff_eq] at hcs
  have hW_nn : 0 <= inner2D n W W := intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hsm := m03_2d_subgroup_H_smoothing_L2_error n H F
  have herr_sq : (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) *
                 (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) <= Δ * Δ :=
    Int.le_trans hcs (Int.le_trans (Int.mul_le_mul_of_nonneg_left hsm hW_nn) hsm_err)
  have herr_le : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) <= Δ := by
    by_cases hle : card2D n H * inner2D n W F - inner2D n W (smoothH n H F) <= Δ
    · exact hle
    · exfalso
      have hgt : Δ < card2D n H * inner2D n W F - inner2D n W (smoothH n H F) := by omega
      have hsq2 : Δ * Δ < (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) *
                          (card2D n H * inner2D n W F - inner2D n W (smoothH n H F)) := by
        have hpos : 0 < card2D n H * inner2D n W F - inner2D n W (smoothH n H F) := by omega
        have a1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hΔ_nn
        have a2 := Int.mul_lt_mul_of_pos_right hgt hpos
        omega
      omega
  have hge_Δ : Δ <= inner2D n F (smoothH n H W) := by
    rw [← m03_2d_subgroup_coset_adjoint_identity n H W F hsymH]
    omega
  refine ⟨hge_Δ, ?_⟩
  have hex_max1 : ∀ (G : Nat → Int) (K : Nat), 0 < K → ∃ i0, i0 < K ∧ ∀ i, i < K → G i <= G i0 := by
    intro G K
    induction K with
    | zero =>
      intro h
      omega
    | succ r ih =>
      intro _
      cases r with
      | zero =>
        refine ⟨0, by omega, ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact Int.le_refl _
      | succ s' =>
        match ih (by omega) with
        | ⟨i0, hi0, hmax0⟩ =>
          by_cases hcmp : G i0 <= G (s' + 1)
          · refine ⟨s' + 1, by omega, ?_⟩
            intro i hi
            by_cases he : i = s' + 1
            · subst he
              exact Int.le_refl _
            · exact Int.le_trans (hmax0 i (by omega)) hcmp
          · refine ⟨i0, by omega, ?_⟩
            intro i hi
            by_cases he : i = s' + 1
            · subst he
              omega
            · exact hmax0 i (by omega)
  let M : Nat := 5 ^ n
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hMM_pos : 0 < M * M := Nat.mul_pos hM_pos hM_pos
  match hex_max1 (fun idx => smoothH n H W (idx / M) (idx % M)) (M * M) hMM_pos with
  | ⟨idx0, hidx0, hmax⟩ =>
    let x0 := idx0 / M
    let y0 := idx0 % M
    have hx0 : x0 < 5 ^ n := (Nat.div_lt_iff_lt_mul hM_pos).mpr hidx0
    have hy0 : y0 < 5 ^ n := Nat.mod_lt idx0 hM_pos
    refine ⟨x0, y0, hx0, hy0, ?_⟩
    have hpt_max : ∀ x y, x < 5 ^ n → y < 5 ^ n → smoothH n H W x y <= smoothH n H W x0 y0 := by
      intro x y hx hy
      have hidx_lt : x * M + y < M * M := by
        have h1 : x + 1 <= M := by omega
        have hm := Nat.mul_le_mul_right M h1
        rw [Nat.succ_mul] at hm
        omega
      have hdiv : (x * M + y) / M = x := by
        rw [Nat.mul_comm x M, Nat.add_comm, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hy, Nat.zero_add]
      have hmod : (x * M + y) % M = y := by
        rw [Nat.mul_comm x M, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      have hm := hmax (x * M + y) hidx_lt
      rw [hdiv, hmod] at hm
      exact hm
    have hub : inner2D n F (smoothH n H W) <=
        intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0 := by
      unfold inner2D
      rw [← intFinSum_mul_right]
      apply intFinSum_mono (5 ^ n)
      intro x hx
      rw [← intFinSum_mul_right]
      apply intFinSum_mono (5 ^ n)
      intro y hy
      exact Int.mul_le_mul_of_nonneg_left (hpt_max x y hx hy) (hF_nn x y hx hy)
    exact Int.le_trans hge_Δ hub

/-! ### Part 3: Non-Vacuity Witnesses for the Conditional Hot-Coset Extraction Theorem -/

private theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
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

private theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c k]
    grind

/-- **NON-VACUITY WITNESS 1 (STRICTLY POSITIVE ALMOST-PERIOD DEFECT ON `F_5 × F_5`)**:
    Jointly satisfies all hypotheses of `m03_2d_almost_period_hot_coset_W_extraction` with
    `n = 1`, `Δ = 50 > 0`, a symmetric 3-element set `H = {(0,0), (1,0), (4,0)}`, non-constant
    `F`, and strictly positive smoothing error `inner2D W W * |H| * ∑_H L2_defect2D F = 300 > 0`. -/
theorem nonvacuity_m03_2d_hot_coset_strict_almost_period_f5 :
    ∃ (H : Nat → Nat → Bool) (W F : Nat → Nat → Int) (Δ : Int),
      0 < Δ ∧
      0 < inner2D 1 W W * (card2D 1 H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D 1 F h g else 0) (5 ^ 1)) (5 ^ 1)) ∧
      (0 <= Δ) ∧
      (∀ x y, x < 5 ^ 1 → y < 5 ^ 1 → 0 <= F x y) ∧
      (∀ h g, h < 5 ^ 1 → g < 5 ^ 1 → H (f5Neg 1 h) (f5Neg 1 g) = H h g) ∧
      (2 * Δ <= card2D 1 H * inner2D 1 W F) ∧
      (inner2D 1 W W * (card2D 1 H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D 1 F h g else 0) (5 ^ 1)) (5 ^ 1)) <= Δ * Δ) ∧
      (Δ <= inner2D 1 F (smoothH 1 H W)) ∧
      (∃ x0 y0, x0 < 5 ^ 1 ∧ y0 < 5 ^ 1 ∧
        Δ <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ 1)) (5 ^ 1) * smoothH 1 H W x0 y0) := by
  let H : Nat → Nat → Bool := fun h g => (h == 0 && g == 0) || (h == 1 && g == 0) || (h == 4 && g == 0)
  let W : Nat → Nat → Int := fun _ _ => 1
  let F : Nat → Nat → Int := fun x y => if x == 0 && y == 0 then 1 else 2
  let Δ : Int := 50
  have hΔ_pos : 0 < Δ := by decide
  have hΔ_nn : 0 <= Δ := by decide
  have hF_nn : ∀ x y, x < 5 ^ 1 → y < 5 ^ 1 → 0 <= F x y := by
    intro x y _ _
    dsimp only [F]
    cases (x == 0 && y == 0) <;> decide
  have hsymH : ∀ h g, h < 5 ^ 1 → g < 5 ^ 1 → H (f5Neg 1 h) (f5Neg 1 g) = H h g := by
    have haux : ∀ h < 5, ∀ g < 5, H (f5Neg 1 h) (f5Neg 1 g) = H h g := by decide
    intro h g hh hg
    exact haux h hh g hg
  have hcorr : 2 * Δ <= card2D 1 H * inner2D 1 W F := by decide
  have hsm_pos : 0 < inner2D 1 W W * (card2D 1 H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D 1 F h g else 0) (5 ^ 1)) (5 ^ 1)) := by decide
  have hsm_err : inner2D 1 W W * (card2D 1 H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D 1 F h g else 0) (5 ^ 1)) (5 ^ 1)) <= Δ * Δ := by decide
  have hres := m03_2d_almost_period_hot_coset_W_extraction 1 H W F Δ hΔ_nn hF_nn hsymH hcorr hsm_err
  exact ⟨H, W, F, Δ, hΔ_pos, hsm_pos, hΔ_nn, hF_nn, hsymH, hcorr, hsm_err, hres.1, hres.2⟩

/-- **NON-VACUITY WITNESS 2 (ALL DIMENSIONS `n : Nat`, DIAGONAL SUBGROUP OF `F_5^n × F_5^n`)**:
    For every dimension `n : Nat`, the diagonal subgroup `H = {(h, h)}` (`|H| = 5^n`),
    scaled diagonal indicators `W, F`, and `Δ = (5^n)^2 > 0` jointly satisfy all hypotheses of
    `m03_2d_almost_period_hot_coset_W_extraction` with exact equality `2 * Δ = |H| * ⟨W, F⟩`. -/
theorem nonvacuity_m03_2d_hot_coset_all_n (n : Nat) :
    ∃ (H : Nat → Nat → Bool) (W F : Nat → Nat → Int) (Δ : Int),
      0 < Δ ∧
      (0 <= Δ) ∧
      (∀ x y, x < 5 ^ n → y < 5 ^ n → 0 <= F x y) ∧
      (∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g) ∧
      (2 * Δ <= card2D n H * inner2D n W F) ∧
      (inner2D n W W * (card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n)) <= Δ * Δ) ∧
      (Δ <= inner2D n F (smoothH n H W)) ∧
      (∃ x0 y0, x0 < 5 ^ n ∧ y0 < 5 ^ n ∧
        Δ <= intFinSum (fun x => intFinSum (fun y => F x y) (5 ^ n)) (5 ^ n) * smoothH n H W x0 y0) := by
  let H : Nat → Nat → Bool := fun h g => h == g
  let W : Nat → Nat → Int := fun x y => if x == y then 1 else 0
  let F : Nat → Nat → Int := fun x y => if x == y then 2 else 0
  let M : Int := ((5 ^ n : Nat) : Int)
  let Δ : Int := M * M
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hΔ_pos : 0 < Δ := Int.mul_pos hM_pos hM_pos
  have hΔ_nn : 0 <= Δ := Int.le_of_lt hΔ_pos
  have hF_nn : ∀ x y, x < 5 ^ n → y < 5 ^ n → 0 <= F x y := by
    intro x y _ _
    dsimp only [F]
    cases (x == y) <;> decide
  have hsymH : ∀ h g, h < 5 ^ n → g < 5 ^ n → H (f5Neg n h) (f5Neg n g) = H h g := by
    intro h g hh hg
    dsimp only [H]
    by_cases heq : h = g
    · subst heq
      simp
    · have hne : f5Neg n h ≠ f5Neg n g := by
        intro hneg
        have hback := congrArg (f5Neg n) hneg
        rw [f5Neg_neg n h hh, f5Neg_neg n g hg] at hback
        exact heq hback
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]
  have hcard : card2D n H = M := by
    unfold card2D
    have hinner : ∀ h, h < 5 ^ n → intFinSum (fun g => if H h g then (1 : Int) else 0) (5 ^ n) = 1 := by
      intro h hh
      calc intFinSum (fun g => if H h g then (1 : Int) else 0) (5 ^ n)
          = intFinSum (fun g => if g = h then (1 : Int) else 0) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun g _ => by
              dsimp only [H]
              by_cases heq : g = h
              · subst heq
                simp
              · have hne : h ≠ g := fun h' => heq h'.symm
                simp [heq, hne])
        _ = 1 := intFinSum_indicator (fun _ => 1) h (5 ^ n) hh
    rw [intFinSum_congr (5 ^ n) hinner, intFinSum_const]
    grind
  have hinnerWF : inner2D n W F = 2 * M := by
    unfold inner2D
    have hrow : ∀ x, x < 5 ^ n → intFinSum (fun y => W x y * F x y) (5 ^ n) = 2 := by
      intro x hx
      calc intFinSum (fun y => W x y * F x y) (5 ^ n)
          = intFinSum (fun y => if y = x then (2 : Int) else 0) (5 ^ n) :=
            intFinSum_congr (5 ^ n) (fun y _ => by
              dsimp only [W, F]
              by_cases heq : y = x
              · subst heq
                simp
              · have hne : x ≠ y := fun h' => heq h'.symm
                simp [heq, hne])
        _ = 2 := intFinSum_indicator (fun _ => 2) x (5 ^ n) hx
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_const]
    grind
  have hcorr : 2 * Δ <= card2D n H * inner2D n W F := by
    rw [hcard, hinnerWF]
    change 2 * (M * M) <= M * (2 * M)
    grind
  have hdef_diag : ∀ h, L2_defect2D n F h h = 0 := by
    intro h
    unfold L2_defect2D
    have hzero : ∀ x, x < 5 ^ n →
        intFinSum (fun y =>
          (F (f5Add n x h) (f5Add n y h) - F x y) * (F (f5Add n x h) (f5Add n y h) - F x y)) (5 ^ n) = 0 := by
      intro x hx
      have hterm : ∀ y, y < 5 ^ n →
          (F (f5Add n x h) (f5Add n y h) - F x y) * (F (f5Add n x h) (f5Add n y h) - F x y) = 0 := by
        intro y hy
        have hiff : (f5Add n x h == f5Add n y h) = (x == y) := by
          by_cases hxy : x = y
          · subst hxy
            simp
          · have hne : f5Add n x h ≠ f5Add n y h := by
              intro hadd
              have hcancel := congrArg (fun u => f5Add n u (f5Neg n h)) hadd
              simp only [f5Add_assoc, f5Add_neg_self] at hcancel
              rw [f5Add_zero_right n x hx, f5Add_zero_right n y hy] at hcancel
              exact hxy hcancel
            rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hxy]
        dsimp only [F]
        rw [hiff]
        grind
      rw [intFinSum_congr (5 ^ n) hterm, intFinSum_zero]
    rw [intFinSum_congr (5 ^ n) hzero, intFinSum_zero]
  have hsm_zero : intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n) = 0 := by
    have hrow : ∀ h, h < 5 ^ n →
        intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n) = 0 := by
      intro h _
      have hterm : ∀ g, g < 5 ^ n → (if H h g then L2_defect2D n F h g else 0) = 0 := by
        intro g _
        dsimp only [H]
        by_cases hhg : h = g
        · subst hhg
          simp [hdef_diag h]
        · simp [hhg]
      rw [intFinSum_congr (5 ^ n) hterm, intFinSum_zero]
    rw [intFinSum_congr (5 ^ n) hrow, intFinSum_zero]
  have hsm_err :
      inner2D n W W * (card2D n H * intFinSum (fun h => intFinSum (fun g => if H h g then L2_defect2D n F h g else 0) (5 ^ n)) (5 ^ n)) <= Δ * Δ := by
    rw [hsm_zero, Int.mul_zero, Int.mul_zero]
    exact int_sq_nonneg Δ
  have hres := m03_2d_almost_period_hot_coset_W_extraction n H W F Δ hΔ_nn hF_nn hsymH hcorr hsm_err
  exact ⟨H, W, F, Δ, hΔ_pos, hΔ_nn, hF_nn, hsymH, hcorr, hsm_err, hres.1, hres.2⟩

end Erdos142.M03_2D_AlmostPeriodMassTransfer
