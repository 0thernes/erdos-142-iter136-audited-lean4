set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M122 — 2D Croot–Sisask Exact `L^2`/`L^4` Sampling Moments & `L^2` Almost-Period Additivity on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_2D_CrootSisask_LpAlmostPeriodCore.lean`
- **Namespace:** `Erdos142.M03_2D_CrootSisask`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to proof-engineering issues (`intFinSum_swap` base-case unfolding,
one-line `have ... := by omega; ...` semicolon scoping in `intFinSum_base5_split` and
`int_sq_nonneg`, un-unfolded `f5Add` in `f5Add_zero_right`/`f5Add_assoc`/`intFinSum_f5_translate`,
missing `Int.pow_one` in `tupleShiftPowSum_p1`, `if`/`Nat` normalization mismatches in
`tupleShiftPowSum_p4`, a redundant trailing `; grind` in `m03_2d_conv_L2_sampling_bound`,
and an undirected `intFinSum_congr` rewrite in `m03_2d_almost_period_triangle_and_difference`).
No mathematical defects were found in any of the 25 original theorem statements. All 25
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by two supplementary theorems:
`m03_2d_conv_L2_sampling_exact` (making explicit the exact variance-minus-mean-square
identity noted in Theorem 3's documentation) and `nonvacuity_m03_2d_croot_sisask`
(confirming non-trivial concrete witness evaluations for all four headline theorems).

**Exact formal boundary:** This module machine-checks in exact integer arithmetic:
(1) `F_5^n` additive group laws and translation invariance of finite sums over `5^n`;
(2) exact `k`-tuple centered moment recursions for `p = 1, 2, 3, 4`, yielding the exact
all-`k` Croot–Sisask sampling identities for `p = 2` (`k >= 1`) and `p = 4` (`k >= 2`)
without Khintchine constants;
(3) the exact 2D centered-translate `L^2` sampling variance identity and upper bound
`∑_{x,y} tuplePowSum M k 2 (g x y) <= k * M^(k + 2) * ‖F‖_2^2` on `F_5^n × F_5^n`; and
(4) exact negation symmetry and 2-step quadratic triangle additivity for the 2D `L^2`
almost-period defect `L2_defect2D`.
This formalizes only the elementary algebraic moment and `L^2` defect-additivity core
of the Croot–Sisask framework; it does not formalize probabilistic/pigeonhole extraction
of a large `L^p` almost-period set, Bogolyubov–Ruzsa / `U^3` inverse bounds, or any
density bound resolving Erdős Problem #142.
-/

namespace Erdos142.M03_2D_CrootSisask

/-! ### Part 1: Finite Sums over `Int`, `F_5^n` Group Arithmetic & Tuple-Moment Recursion -/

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

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c k]
    push_cast
    grind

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
    have hs : ∀ k, intFinSum f (5 * m + k) =
        intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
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
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_add_sq_le (a b : Int) : (a + b) * (a + b) <= 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  grind

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5ScaleNat (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => f5Add n (f5ScaleNat n m x) x

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    change (x % 5 + 0 % 5) % 5 + 5 * f5Add n (x / 5) (0 / 5) = x
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdiv := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    change (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) =
           (y % 5 + x % 5) % 5 + 5 * f5Add n (y / 5) (x / 5)
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    have hm1 : f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
      change ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
      change ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : f5Add (n + 1) y z % 5 = (y % 5 + z % 5) % 5 := by
      change ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : f5Add (n + 1) y z / 5 = f5Add n (y / 5) (z / 5) := by
      change ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    change (f5Add (n + 1) x y % 5 + z % 5) % 5 + 5 * f5Add n (f5Add (n + 1) x y / 5) (z / 5) =
           (x % 5 + f5Add (n + 1) y z % 5) % 5 + 5 * f5Add n (x / 5) (f5Add (n + 1) y z / 5)
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    change (x % 5 + ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5) % 5 +
           5 * f5Add n (x / 5) (((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5) = 0
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have hlt : x % 5 < 5 := Nat.mod_lt x (by omega)
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        change ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) =
               (r + a % 5) % 5 + 5 * f5Add n q (a / 5)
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

/-! ### Part 2: THEOREMS 1 & 2 — Exact `L^2` & `L^4` Croot–Sisask Sampling Identities for All `k` -/

/-- Exact sum over ALL `k`-tuples `(i_1, ..., i_k) ∈ {0..M-1}^k` of `(acc + g i_1 + ... + g i_k)^p`. -/
def tupleShiftPowSum (M : Nat) (p : Nat) (g : Nat → Int) : Nat → Int → Int
  | 0, acc => acc ^ p
  | k + 1, acc => intFinSum (fun i => tupleShiftPowSum M p g k (acc + g i)) M

def tuplePowSum (M k p : Nat) (g : Nat → Int) : Int := tupleShiftPowSum M p g k 0

theorem tupleShiftPowSum_p1 (M : Nat) (g : Nat → Int) (hzero : intFinSum g M = 0) :
    ∀ k acc, tupleShiftPowSum M 1 g k acc = ((M : Int) ^ k) * acc
  | 0, acc => by
    simp [tupleShiftPowSum]
    grind
  | k + 1, acc => by
    unfold tupleShiftPowSum
    rw [intFinSum_congr M (fun i _ => tupleShiftPowSum_p1 M g hzero k (acc + g i))]
    rw [intFinSum_mul_left, intFinSum_add, intFinSum_const, hzero, Int.add_zero]
    rw [Int.pow_succ]
    grind

theorem tupleShiftPowSum_p2 (M : Nat) (g : Nat → Int) (hzero : intFinSum g M = 0) :
    ∀ k acc, tupleShiftPowSum M 2 g k acc =
      ((M : Int) ^ k) * (acc * acc) +
      (if k = 0 then 0 else (k : Int) * ((M : Int) ^ (k - 1)) * intFinSum (fun i => g i * g i) M)
  | 0, acc => by
    simp [tupleShiftPowSum]
    grind
  | k + 1, acc => by
    unfold tupleShiftPowSum
    rw [intFinSum_congr M (fun i _ => tupleShiftPowSum_p2 M g hzero k (acc + g i))]
    rw [intFinSum_add, intFinSum_mul_left, intFinSum_const]
    have hexp : intFinSum (fun i => (acc + g i) * (acc + g i)) M =
                (M : Int) * (acc * acc) + intFinSum (fun i => g i * g i) M := by
      rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
            (acc + g i) * (acc + g i) = acc * acc + (2 * acc) * g i + g i * g i)]
      rw [intFinSum_add, intFinSum_add, intFinSum_const, intFinSum_mul_left, hzero,
          Int.mul_zero, Int.add_zero]
    rw [hexp]
    cases k with
    | zero =>
      simp
      grind
    | succ r =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [Int.pow_succ (M : Int) (r + 1), Int.pow_succ (M : Int) r]
      push_cast
      grind

/-- **MAIN THEOREM 1 (EXACT `L^2` CROOT–SISASK SAMPLING VARIANCE IDENTITY — ALL `k >= 1`)**:
    For EVERY `M : Nat`, EVERY `k >= 1`, and ANY centered `g` (`∑_{i < M} g i = 0`):
      `tuplePowSum M k 2 g = k * M^(k - 1) * ∑_{i < M} (g i)^2`. -/
theorem cs_exact_L2_sampling_variance_all_k (M k : Nat) (hk : 1 <= k) (g : Nat → Int)
    (hzero : intFinSum g M = 0) :
    tuplePowSum M k 2 g = (k : Int) * ((M : Int) ^ (k - 1)) * intFinSum (fun i => g i * g i) M := by
  unfold tuplePowSum
  rw [tupleShiftPowSum_p2 M g hzero k 0]
  have hne : k ≠ 0 := by omega
  simp [hne]

theorem tupleShiftPowSum_p3 (M : Nat) (g : Nat → Int) (hzero : intFinSum g M = 0) :
    ∀ k acc, tupleShiftPowSum M 3 g k acc =
      ((M : Int) ^ k) * (acc * acc * acc) +
      (if k = 0 then 0 else
        3 * (k : Int) * ((M : Int) ^ (k - 1)) * acc * intFinSum (fun i => g i * g i) M +
        (k : Int) * ((M : Int) ^ (k - 1)) * intFinSum (fun i => g i * g i * g i) M)
  | 0, acc => by
    simp [tupleShiftPowSum]
    grind
  | k + 1, acc => by
    unfold tupleShiftPowSum
    rw [intFinSum_congr M (fun i _ => tupleShiftPowSum_p3 M g hzero k (acc + g i))]
    have hcube : intFinSum (fun i => (acc + g i) * (acc + g i) * (acc + g i)) M =
        (M : Int) * (acc * acc * acc) + 3 * acc * intFinSum (fun i => g i * g i) M +
        intFinSum (fun i => g i * g i * g i) M := by
      rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
            (acc + g i) * (acc + g i) * (acc + g i) =
            (acc * acc * acc + (3 * (acc * acc)) * g i) + (3 * acc) * (g i * g i) + g i * g i * g i)]
      rw [intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_const, intFinSum_mul_left,
          hzero, Int.mul_zero, Int.add_zero, intFinSum_mul_left]
    cases k with
    | zero =>
      simp only [ite_true, Int.add_zero, Int.pow_zero, Int.one_mul,
                 Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [hcube]
      push_cast
      grind
    | succ r =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [intFinSum_add, intFinSum_add, intFinSum_mul_left, hcube, intFinSum_const]
      have hlin : intFinSum (fun i =>
            3 * ((r + 1 : Nat) : Int) * ((M : Int) ^ r) * (acc + g i) *
            intFinSum (fun j => g j * g j) M) M =
          3 * ((r + 1 : Nat) : Int) * ((M : Int) ^ (r + 1)) * acc *
            intFinSum (fun j => g j * g j) M := by
        rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
              3 * ((r + 1 : Nat) : Int) * ((M : Int) ^ r) * (acc + g i) * intFinSum (fun j => g j * g j) M =
              (3 * ((r + 1 : Nat) : Int) * ((M : Int) ^ r) * intFinSum (fun j => g j * g j) M) * (acc + g i))]
        rw [intFinSum_mul_left, intFinSum_add, intFinSum_const, hzero, Int.add_zero, Int.pow_succ (M : Int) r]
        grind
      rw [hlin, Int.pow_succ (M : Int) (r + 1), Int.pow_succ (M : Int) r]
      push_cast
      grind

theorem tupleShiftPowSum_p4 (M : Nat) (g : Nat → Int) (hzero : intFinSum g M = 0) :
    ∀ k acc, tupleShiftPowSum M 4 g k acc =
      ((M : Int) ^ k) * (acc * acc * acc * acc) +
      (if k = 0 then 0 else
        6 * (k : Int) * ((M : Int) ^ (k - 1)) * (acc * acc) * intFinSum (fun i => g i * g i) M +
        4 * (k : Int) * ((M : Int) ^ (k - 1)) * acc * intFinSum (fun i => g i * g i * g i) M +
        (k : Int) * ((M : Int) ^ (k - 1)) * intFinSum (fun i => (g i * g i) * (g i * g i)) M) +
      (if k <= 1 then 0 else
        3 * (k : Int) * ((k - 1 : Nat) : Int) * ((M : Int) ^ (k - 2)) *
          (intFinSum (fun i => g i * g i) M * intFinSum (fun i => g i * g i) M))
  | 0, acc => by
    simp [tupleShiftPowSum]
    grind
  | k + 1, acc => by
    unfold tupleShiftPowSum
    rw [intFinSum_congr M (fun i _ => tupleShiftPowSum_p4 M g hzero k (acc + g i))]
    let S2 := intFinSum (fun i => g i * g i) M
    let S3 := intFinSum (fun i => g i * g i * g i) M
    let S4 := intFinSum (fun i => (g i * g i) * (g i * g i)) M
    have hquad : intFinSum (fun i => (acc + g i) * (acc + g i) * (acc + g i) * (acc + g i)) M =
        (M : Int) * (acc * acc * acc * acc) + 6 * (acc * acc) * S2 + 4 * acc * S3 + S4 := by
      rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
            (acc + g i) * (acc + g i) * (acc + g i) * (acc + g i) =
            ((acc * acc * acc * acc + (4 * (acc * acc * acc)) * g i) +
              (6 * (acc * acc)) * (g i * g i) + (4 * acc) * (g i * g i * g i)) +
              (g i * g i) * (g i * g i))]
      rw [intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_const,
          intFinSum_mul_left, hzero, Int.mul_zero, Int.add_zero, intFinSum_mul_left, intFinSum_mul_left]
    have hsq_sum : intFinSum (fun i => (acc + g i) * (acc + g i)) M = (M : Int) * (acc * acc) + S2 := by
      rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
            (acc + g i) * (acc + g i) = acc * acc + (2 * acc) * g i + g i * g i)]
      rw [intFinSum_add, intFinSum_add, intFinSum_const, intFinSum_mul_left, hzero,
          Int.mul_zero, Int.add_zero]
    have hlin_sum : intFinSum (fun i => acc + g i) M = (M : Int) * acc := by
      rw [intFinSum_add, intFinSum_const, hzero, Int.add_zero]
    cases k with
    | zero =>
      have h0le1 : (0 : Nat) <= 1 := by omega
      have h1le1 : (0 + 1 : Nat) <= 1 := by omega
      simp only [h0le1, h1le1, ite_true, Int.add_zero, Int.pow_zero, Int.one_mul,
                 Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [hquad]
      push_cast
      grind
    | succ r =>
      cases r with
      | zero =>
        have h1le1 : (0 + 1 : Nat) <= 1 := by omega
        have h2gt1 : ¬((0 + 1 + 1 : Nat) <= 1) := by omega
        simp only [h1le1, h2gt1, ite_true, ite_false, Int.add_zero,
                   Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_mul_left, hquad]
        have ha : intFinSum (fun i =>
              6 * ((0 + 1 : Nat) : Int) * ((M : Int) ^ 0) * ((acc + g i) * (acc + g i)) * S2) M =
            6 * ((M : Int) * (acc * acc) + S2) * S2 := by
          rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
                6 * ((0 + 1 : Nat) : Int) * ((M : Int) ^ 0) * ((acc + g i) * (acc + g i)) * S2 =
                (6 * S2) * ((acc + g i) * (acc + g i))), intFinSum_mul_left, hsq_sum]
          grind
        have hb : intFinSum (fun i =>
              4 * ((0 + 1 : Nat) : Int) * ((M : Int) ^ 0) * (acc + g i) * S3) M =
            4 * ((M : Int) * acc) * S3 := by
          rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
                4 * ((0 + 1 : Nat) : Int) * ((M : Int) ^ 0) * (acc + g i) * S3 =
                (4 * S3) * (acc + g i)), intFinSum_mul_left, hlin_sum]
          grind
        have hc : intFinSum (fun _ => ((0 + 1 : Nat) : Int) * ((M : Int) ^ 0) * S4) M =
            (M : Int) * S4 := by
          rw [intFinSum_const]
          simp
        rw [ha, hb, hc]
        have hp2 : (M : Int) ^ (0 + 1 + 1) = (M : Int) * (M : Int) := by
          rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]
          grind
        have hp1 : (M : Int) ^ (0 + 1) = (M : Int) := by
          rw [Int.pow_succ, Int.pow_zero]
          grind
        have hsub0 : 0 + 1 + 1 - 2 = 0 := by omega
        rw [hsub0, hp2, hp1, Int.pow_zero]
        push_cast
        grind
      | succ t =>
        have hge2 : ¬(t + 1 + 1 <= 1) := by omega
        have hge3 : ¬(t + 1 + 1 + 1 <= 1) := by omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
                   Nat.add_sub_cancel, hge2, hge3]
        rw [intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_add,
            intFinSum_mul_left, hquad, intFinSum_const, intFinSum_const]
        have ha : intFinSum (fun i =>
              6 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * ((acc + g i) * (acc + g i)) * S2) M =
            (6 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * S2) * ((M : Int) * (acc * acc) + S2) := by
          rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
                6 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * ((acc + g i) * (acc + g i)) * S2 =
                (6 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * S2) * ((acc + g i) * (acc + g i))),
              intFinSum_mul_left, hsq_sum]
        have hb : intFinSum (fun i =>
              4 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * (acc + g i) * S3) M =
            (4 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * S3) * ((M : Int) * acc) := by
          rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
                4 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * (acc + g i) * S3 =
                (4 * ((t + 1 + 1 : Nat) : Int) * ((M : Int) ^ (t + 1)) * S3) * (acc + g i)),
              intFinSum_mul_left, hlin_sum]
        rw [ha, hb]
        have hsub2 : t + 1 + 1 + 1 - 2 = t + 1 := by omega
        have hsub2' : t + 1 + 1 - 2 = t := by omega
        rw [hsub2, hsub2']
        have hp1 : (M : Int) ^ (t + 1 + 1 + 1) = (M : Int) ^ (t + 1 + 1) * (M : Int) :=
          Int.pow_succ (M : Int) (t + 1 + 1)
        have hp2 : (M : Int) ^ (t + 1 + 1) = (M : Int) ^ (t + 1) * (M : Int) :=
          Int.pow_succ (M : Int) (t + 1)
        have hp3 : (M : Int) ^ (t + 1) = (M : Int) ^ t * (M : Int) :=
          Int.pow_succ (M : Int) t
        rw [hp1, hp2, hp3]
        push_cast
        grind

/-- **MAIN THEOREM 2 (EXACT `L^4` CROOT–SISASK SAMPLING MOMENT IDENTITY — ALL `k >= 2`, ZERO KHINTCHINE)**:
    For EVERY `M : Nat`, EVERY `k >= 2`, and ANY centered `g` (`∑_{i < M} g i = 0`):
      `tuplePowSum M k 4 g = k * M^(k - 1) * ∑ g^4 + 3 * k * (k - 1) * M^(k - 2) * (∑ g^2)^2`. -/
theorem cs_exact_L4_sampling_moment_all_k (M k : Nat) (hk : 2 <= k) (g : Nat → Int)
    (hzero : intFinSum g M = 0) :
    tuplePowSum M k 4 g =
    (k : Int) * ((M : Int) ^ (k - 1)) * intFinSum (fun i => (g i * g i) * (g i * g i)) M +
    3 * (k : Int) * ((k - 1 : Nat) : Int) * ((M : Int) ^ (k - 2)) *
      (intFinSum (fun i => g i * g i) M * intFinSum (fun i => g i * g i) M) := by
  unfold tuplePowSum
  rw [tupleShiftPowSum_p4 M g hzero k 0]
  have hne0 : k ≠ 0 := by omega
  have hgt1 : ¬(k <= 1) := by omega
  simp [hne0, hgt1]

/-! ### Part 3: THEOREMS 3 & 4 — 2D Convolution Sampling & `L^2` Almost-Period Additivity on `F_5^n × F_5^n` -/

def L2_defect2D (n : Nat) (F : Nat → Nat → Int) (t1 t2 : Nat) : Int :=
  intFinSum (fun x => intFinSum (fun y =>
    (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)) (5 ^ n)) (5 ^ n)

/-- **SUPPLEMENTARY EXACT IDENTITY (THEOREM 3 PART (2))**:
    For any `n, M`, any `k >= 1`, any shift list `(a1 i, a2 i)`, and any 2D weight `F`:
      `∑_{x, y} tuplePowSum M k 2 (g x y) = k * M^(k - 1) * (M^3 * ‖F‖_2^2 - M * ‖C‖_2^2)`. -/
theorem m03_2d_conv_L2_sampling_exact (n M k : Nat) (hk : 1 <= k) (a1 a2 : Nat → Nat)
    (F : Nat → Nat → Int) :
    let C : Nat → Nat → Int := fun x y => intFinSum (fun i => F (f5Add n x (a1 i)) (f5Add n y (a2 i))) M
    let g : Nat → Nat → Nat → Int := fun x y i => (M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) - C x y
    let normF2 := intFinSum (fun x => intFinSum (fun y => F x y * F x y) (5 ^ n)) (5 ^ n)
    let normC2 := intFinSum (fun x => intFinSum (fun y => C x y * C x y) (5 ^ n)) (5 ^ n)
    intFinSum (fun x => intFinSum (fun y => tuplePowSum M k 2 (g x y)) (5 ^ n)) (5 ^ n) =
    (k : Int) * ((M : Int) ^ (k - 1)) *
      (((M : Int) * (M : Int) * (M : Int)) * normF2 - (M : Int) * normC2) := by
  intro C g normF2 normC2
  have hzero : ∀ x y, intFinSum (g x y) M = 0 := by
    intro x y
    unfold g
    have hsub : ∀ i, (M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) - C x y =
                     (M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) + (- C x y) := fun _ => by omega
    rw [intFinSum_congr M (fun i _ => hsub i), intFinSum_add, intFinSum_mul_left, intFinSum_const]
    unfold C
    grind
  have hpt : ∀ x y, tuplePowSum M k 2 (g x y) =
      (k : Int) * ((M : Int) ^ (k - 1)) *
        ((M : Int) * (M : Int) *
          intFinSum (fun i => F (f5Add n x (a1 i)) (f5Add n y (a2 i)) * F (f5Add n x (a1 i)) (f5Add n y (a2 i))) M +
          (-(M : Int)) * (C x y * C x y)) := by
    intro x y
    rw [cs_exact_L2_sampling_variance_all_k M k hk (g x y) (hzero x y)]
    congr 1
    unfold g
    rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M →
          ((M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) - C x y) *
          ((M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) - C x y) =
          ((M : Int) * (M : Int)) * (F (f5Add n x (a1 i)) (f5Add n y (a2 i)) * F (f5Add n x (a1 i)) (f5Add n y (a2 i))) +
          (-(2 * (M : Int) * C x y)) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) + C x y * C x y)]
    rw [intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_const]
    unfold C
    grind
  have htrans : intFinSum (fun x => intFinSum (fun y =>
      intFinSum (fun i => F (f5Add n x (a1 i)) (f5Add n y (a2 i)) * F (f5Add n x (a1 i)) (f5Add n y (a2 i))) M) (5 ^ n)) (5 ^ n) =
      (M : Int) * normF2 := by
    rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_swap _ (5 ^ n) M), intFinSum_swap]
    rw [intFinSum_congr M (fun i _ => by
      rw [intFinSum_congr (5 ^ n) (fun x _ =>
            intFinSum_f5_translate (fun y' => F (f5Add n x (a1 i)) y' * F (f5Add n x (a1 i)) y') n (a2 i)),
          intFinSum_f5_translate (fun x' => intFinSum (fun y' => F x' y' * F x' y') (5 ^ n)) n (a1 i)]),
        intFinSum_const]
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_congr (5 ^ n) (fun y _ => hpt x y))]
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left _ _ (5 ^ n)), intFinSum_mul_left]
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_add _ _ (5 ^ n)), intFinSum_add]
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left _ _ (5 ^ n)), intFinSum_mul_left]
  rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_mul_left _ _ (5 ^ n)), intFinSum_mul_left]
  rw [htrans]
  grind

/-- **MAIN THEOREM 3 (EXACT 2D `L^2` CENTERED-TRANSLATE SAMPLING BOUND ON `F_5^n × F_5^n`)**:
    For ANY finite list of `M` sample shifts `(a1 i, a2 i)` (`i < M`) and ANY 2D weight `F : F_5^n × F_5^n → Int`:
    letting `C x y := ∑_{i < M} F(x + a1 i, y + a2 i)` and `g x y i := M * F(x + a1 i, y + a2 i) - C x y`:
      (1) `∑_{i < M} g x y i = 0` identically,
      (2) `∑_{x, y} tuplePowSum M k 2 (g x y) = k * M^(k - 1) * (M^3 * ‖F‖_2^2 - M * ‖C‖_2^2)` (exact!), and
      (3) `∑_{x, y} tuplePowSum M k 2 (g x y) <= k * M^(k + 2) * ∑_{x, y} F(x, y)^2`. -/
theorem m03_2d_conv_L2_sampling_bound (n M k : Nat) (hk : 1 <= k) (a1 a2 : Nat → Nat)
    (F : Nat → Nat → Int) :
    let C : Nat → Nat → Int := fun x y => intFinSum (fun i => F (f5Add n x (a1 i)) (f5Add n y (a2 i))) M
    let g : Nat → Nat → Nat → Int := fun x y i => (M : Int) * F (f5Add n x (a1 i)) (f5Add n y (a2 i)) - C x y
    let normF2 := intFinSum (fun x => intFinSum (fun y => F x y * F x y) (5 ^ n)) (5 ^ n)
    intFinSum (fun x => intFinSum (fun y => tuplePowSum M k 2 (g x y)) (5 ^ n)) (5 ^ n) <=
    (k : Int) * ((M : Int) ^ (k + 2)) * normF2 := by
  intro C g normF2
  let normC2 := intFinSum (fun x => intFinSum (fun y => C x y * C x y) (5 ^ n)) (5 ^ n)
  have hexact := m03_2d_conv_L2_sampling_exact n M k hk a1 a2 F
  dsimp only at hexact
  rw [hexact]
  have hfac_nn : (0 : Int) <= (k : Int) * ((M : Int) ^ (k - 1)) :=
    Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
  have hnormC2_nn : 0 <= normC2 :=
    intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => int_sq_nonneg _))
  have hMC_nn : 0 <= (M : Int) * normC2 := Int.mul_nonneg (by omega) hnormC2_nn
  have hm := Int.mul_le_mul_of_nonneg_left (by omega :
    ((M : Int) * (M : Int) * (M : Int)) * normF2 - (M : Int) * normC2 <=
    ((M : Int) * (M : Int) * (M : Int)) * normF2) hfac_nn
  have hpow : (M : Int) ^ (k + 2) = (M : Int) ^ (k - 1) * ((M : Int) * (M : Int) * (M : Int)) := by
    have hk2 : k + 2 = (k - 1) + 3 := by omega
    rw [hk2, Int.pow_add, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero]
    grind
  rw [hpow]
  grind

/-- **MAIN THEOREM 4 (EXACT `L^2` ALMOST-PERIOD NEGATION SYMMETRY & 2-STEP TRIANGLE ADDITIVITY)**:
    For EVERY `n : Nat`, ANY `F : F_5^n × F_5^n → Int`, and ANY shifts `(t1, t2), (u1, u2) ∈ F_5^n × F_5^n`:
      (a) `L2_defect2D n F (f5Neg n t1) (f5Neg n t2) = L2_defect2D n F t1 t2`, AND
      (b) `L2_defect2D n F (f5Add n t1 u1) (f5Add n t2 u2) <= 2 * (L2_defect2D n F t1 t2 + L2_defect2D n F u1 u2)`. -/
theorem m03_2d_almost_period_triangle_and_difference (n : Nat) (F : Nat → Nat → Int) (t1 t2 u1 u2 : Nat) :
    L2_defect2D n F (f5Neg n t1) (f5Neg n t2) = L2_defect2D n F t1 t2 ∧
    L2_defect2D n F (f5Add n t1 u1) (f5Add n t2 u2) <= 2 * (L2_defect2D n F t1 t2 + L2_defect2D n F u1 u2) := by
  constructor
  · unfold L2_defect2D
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
  · unfold L2_defect2D
    let A : Nat → Nat → Int := fun x y =>
      (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2)) *
      (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))
    let B : Nat → Nat → Int := fun x y =>
      (F (f5Add n x t1) (f5Add n y t2) - F x y) * (F (f5Add n x t1) (f5Add n y t2) - F x y)
    have hpt : ∀ x y,
        (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) *
        (F (f5Add n x (f5Add n t1 u1)) (f5Add n y (f5Add n t2 u2)) - F x y) <=
        2 * (A x y + B x y) := by
      intro x y
      rw [← f5Add_assoc n x t1 u1, ← f5Add_assoc n y t2 u2]
      have h := int_add_sq_le
        (F (f5Add n (f5Add n x t1) u1) (f5Add n (f5Add n y t2) u2) - F (f5Add n x t1) (f5Add n y t2))
        (F (f5Add n x t1) (f5Add n y t2) - F x y)
      dsimp only [A, B]
      grind
    have hmono := intFinSum_mono (5 ^ n) (fun x _ => intFinSum_mono (5 ^ n) (fun y _ => hpt x y))
    have hsplit : intFinSum (fun x => intFinSum (fun y => 2 * (A x y + B x y)) (5 ^ n)) (5 ^ n) =
        2 * (intFinSum (fun x => intFinSum (fun y => A x y) (5 ^ n)) (5 ^ n) +
             intFinSum (fun x => intFinSum (fun y => B x y) (5 ^ n)) (5 ^ n)) := by
      rw [intFinSum_congr (5 ^ n) (fun x _ => by rw [intFinSum_mul_left, intFinSum_add]),
          intFinSum_mul_left, intFinSum_add]
    have htr : intFinSum (fun x => intFinSum (fun y => A x y) (5 ^ n)) (5 ^ n) =
        intFinSum (fun x => intFinSum (fun y =>
          (F (f5Add n x u1) (f5Add n y u2) - F x y) * (F (f5Add n x u1) (f5Add n y u2) - F x y)) (5 ^ n)) (5 ^ n) := by
      dsimp only [A]
      rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_f5_translate (fun y' =>
            (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y') *
            (F (f5Add n (f5Add n x t1) u1) (f5Add n y' u2) - F (f5Add n x t1) y')) n t2)]
      exact intFinSum_f5_translate (fun x' => intFinSum (fun y' =>
            (F (f5Add n x' u1) (f5Add n y' u2) - F x' y') *
            (F (f5Add n x' u1) (f5Add n y' u2) - F x' y')) (5 ^ n)) n t1
    rw [hsplit, htr] at hmono
    dsimp only [B] at hmono
    omega

/-! ### Part 4: Concrete Non-Vacuity & Witness Verification -/

/-- Concrete non-trivial witness verifying non-vacuity of all four main theorems on `F_5^1`:
    1. Centered 3-point weight `g = (2, -1, -1)` at `k = 2` yields exact `L^2` moment `36`
       and exact `L^4` moment `324`.
    2. Point mass `F = 1_{(0,0)}` on `F_5^1 × F_5^1` with 2 shifts `(0,0), (1,0)` at `k = 2`
       yields exact 2D sampling sum `16 <= 32`.
    3. `L2_defect2D` on `1_{(0,0)}` at shift `(1,0)` equals `2`, equals its negation at `(4,0)`,
       and satisfies the 2-step triangle bound `2 <= 2 * (2 + 2) = 8` at `(2,0)`. -/
theorem nonvacuity_m03_2d_croot_sisask :
    let g : Nat → Int := fun i => if i = 0 then 2 else -1
    let F : Nat → Nat → Int := fun x y => if x = 0 ∧ y = 0 then 1 else 0
    intFinSum g 3 = 0 ∧
    tuplePowSum 3 2 2 g = 36 ∧
    tuplePowSum 3 2 4 g = 324 ∧
    L2_defect2D 1 F 1 0 = 2 ∧
    L2_defect2D 1 F (f5Neg 1 1) (f5Neg 1 0) = 2 ∧
    L2_defect2D 1 F (f5Add 1 1 1) (f5Add 1 0 0) = 2 ∧
    (let a1 : Nat → Nat := fun i => i
     let a2 : Nat → Nat := fun _ => 0
     let C : Nat → Nat → Int := fun x y => intFinSum (fun i => F (f5Add 1 x (a1 i)) (f5Add 1 y (a2 i))) 2
     let g2 : Nat → Nat → Nat → Int := fun x y i => (2 : Int) * F (f5Add 1 x (a1 i)) (f5Add 1 y (a2 i)) - C x y
     intFinSum (fun x => intFinSum (fun y => tuplePowSum 2 2 2 (g2 x y)) (5 ^ 1)) (5 ^ 1) = 16) := by
  intro g F
  have hzero : intFinSum g 3 = 0 := by decide
  have hL2 : tuplePowSum 3 2 2 g = 36 := by
    rw [cs_exact_L2_sampling_variance_all_k 3 2 (by omega) g hzero]
    decide
  have hL4 : tuplePowSum 3 2 4 g = 324 := by
    rw [cs_exact_L4_sampling_moment_all_k 3 2 (by omega) g hzero]
    decide
  have hd1 : L2_defect2D 1 F 1 0 = 2 := by decide
  have htri := m03_2d_almost_period_triangle_and_difference 1 F 1 0 1 0
  have hdneg : L2_defect2D 1 F (f5Neg 1 1) (f5Neg 1 0) = 2 := by
    rw [htri.1, hd1]
  have hd2 : L2_defect2D 1 F (f5Add 1 1 1) (f5Add 1 0 0) = 2 := by decide
  have h2d :
      (let a1 : Nat → Nat := fun i => i
       let a2 : Nat → Nat := fun _ => 0
       let C : Nat → Nat → Int := fun x y => intFinSum (fun i => F (f5Add 1 x (a1 i)) (f5Add 1 y (a2 i))) 2
       let g2 : Nat → Nat → Nat → Int := fun x y i => (2 : Int) * F (f5Add 1 x (a1 i)) (f5Add 1 y (a2 i)) - C x y
       intFinSum (fun x => intFinSum (fun y => tuplePowSum 2 2 2 (g2 x y)) (5 ^ 1)) (5 ^ 1) = 16) := by
    have hex := m03_2d_conv_L2_sampling_exact 1 2 2 (by omega) (fun i => i) (fun _ => 0) F
    dsimp only at hex ⊢
    change intFinSum (fun x => intFinSum (fun y =>
      tuplePowSum 2 2 2 (fun i => ((2 : Nat) : Int) * F (f5Add 1 x i) (f5Add 1 y 0) -
        intFinSum (fun i => F (f5Add 1 x i) (f5Add 1 y 0)) 2)) (5 ^ 1)) (5 ^ 1) = 16
    rw [hex]
    decide
  exact ⟨hzero, hL2, hL4, hd1, hdneg, hd2, h2d⟩

end Erdos142.M03_2D_CrootSisask
