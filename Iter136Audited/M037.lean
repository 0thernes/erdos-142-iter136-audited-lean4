set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M037 — Exact Gowers `U^4` Generalized von Neumann Control for 5-APs on `F_7^n`

- **Original atlas filename:** `F7_Gowers_U4_5AP_Bridge.lean`
- **Namespace:** `Erdos142.F7GowersU4`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module establishes an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to (1) proof-script incompatibilities (`intFinSum_swap` base case,
let-bound terms in `omega`, semicolon-chained `have` blocks) and (2) an unfinished
final combination block in `f7_5ap_gvn_u4_exact` that aborted with three unresolved
placeholder identifiers (`sorry_not_needed` twice and `sorry_combine` once). Every
single one of the 39 original theorem statements is mathematically true and is proved
here **verbatim without weakening** in standalone zero-import Lean 4.36.0 Core.

**What IS proved here:**
1. Exact finite signed-sum algebra (`intFinSum`), base-7 digit splitting, 1D/2D/3D/4D
   integer Cauchy–Schwarz inequalities via a unified inductive lifter, and exact
   vector-space arithmetic (`f7Add`, `f7Neg`, `f7Sub`, `f7Scale`) on `F_7^n` with
   bijective translation and nonzero scalar dilation invariance (`intFinSum_f7Add_eq`,
   `intFinSum_f7Scale_eq`).
2. Exact unnormalized integer Gowers norms `U1_f7`, `U2_f7`, `U3_f7`, `U4_f7`, their
   multi-sum cube expansions (`U1_f7_eq_double_sum` through `U4_f7_eq_quint_sum`),
   and 1-boundedness upper bounds (`L2_f7_le_of_abs_le_one`,
   `U2_f7_sq_le_of_abs_le_one`, `U3_f7_sq_le_of_abs_le_one`).
3. **Unconditional bound-free 5-AP `U^4` Generalized von Neumann (`f7_5ap_gvn_u4_exact`):**
   for every dimension `n : Nat` and all `f0, f1, f2, f3, f4 : Nat → Int`,
   `(T5_f7 n f0 f1 f2 f3 f4) ^ 16 <= (7 ^ n : Int) * (L2_f7 n f0) ^ 8 * (L2_f7 n f1) ^ 8 * (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 * U3_f7 n (fun x => f3 x * f3 x) * U4_f7 n f4`.
4. **Supplementary 1-bounded corollary & sharpness/nonvacuity checks:**
   `f7_5ap_gvn_u4_bounded` derives the classical normalized constant-1 5-AP `U^4` control
   `(T5_f7 n f0 f1 f2 f3 f4) ^ 16 <= (7 ^ n : Int) ^ 27 * U4_f7 n f4` whenever
   `|f0|, |f1|, |f2|, |f3| <= 1` on `F_7^n`; `f7_5ap_gvn_u4_exact_attained` and
   `nonvacuity_f7_5ap_gvn_u4_bounded` prove exact equality attainment and nonvacuity at
   the constant-1 function for every `n : Nat`.

**What is NOT proved:** This module formalizes a known finite-field Gowers-norm control
inequality (Gowers 2001) on `F_7^n`. It does not formalize the `U^4` inverse theorem,
cubic phase extraction, 5-AP density-increment bounds on `F_7^n`, or integer `r_5(N)`
bounds, and does not resolve Erdős Problem #142.
-/

namespace Erdos142.F7GowersU4

/-! ### Part 1: Finite Sums over `Int`, Cauchy-Schwarz & Exact `F_7^n` Arithmetic -/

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
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha)
    (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sq_le_one {x : Int} (hlo : -1 <= x) (hhi : x <= 1) : x * x <= 1 := by
  have h1 : 0 <= (1 - x) * (1 + x) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Exact integer Cauchy-Schwarz inequality `(∑ a_i b_i)^2 <= (∑ a_i^2)(∑ b_i^2)`. -/
theorem int_cauchy_schwarz (a b : Nat → Int) :
    ∀ k, (intFinSum (fun i => a i * b i) k) * (intFinSum (fun i => a i * b i) k) <=
         (intFinSum (fun i => a i * a i) k) * (intFinSum (fun i => b i * b i) k)
  | 0 => by simp [intFinSum]
  | k + 1 => by
    have ih := int_cauchy_schwarz a b k
    let SA := intFinSum (fun i => a i * a i) k
    let SB := intFinSum (fun i => b i * b i) k
    let SAB := intFinSum (fun i => a i * b i) k
    have ih' : SAB * SAB <= SA * SB := ih
    have hdiff : 0 <= intFinSum (fun i => (a i * b k - a k * b i) * (a i * b k - a k * b i)) k :=
      intFinSum_nonneg k (fun _ _ => int_sq_nonneg _)
    have hexp : intFinSum (fun i => (a i * b k - a k * b i) * (a i * b k - a k * b i)) k =
                SA * (b k * b k) + (a k * a k) * SB - 2 * (a k * b k) * SAB := by
      have hpt : ∀ i, i < k → (a i * b k - a k * b i) * (a i * b k - a k * b i) =
                  (a i * a i) * (b k * b k) + (a k * a k) * (b i * b i) -
                  2 * (a k * b k) * (a i * b i) := by
        intro i _
        grind
      rw [intFinSum_congr k hpt, intFinSum_sub, intFinSum_add,
          intFinSum_mul_right, intFinSum_mul_left, intFinSum_mul_left]
    simp only [intFinSum]
    change (SAB + a k * b k) * (SAB + a k * b k) <= (SA + a k * a k) * (SB + b k * b k)
    have hre : (SA + a k * a k) * (SB + b k * b k) - (SAB + a k * b k) * (SAB + a k * b k) =
               (SA * SB - SAB * SAB) +
               (SA * (b k * b k) + (a k * a k) * SB - 2 * (a k * b k) * SAB) := by
      grind
    omega

/-- Reusable 1-step Cauchy-Schwarz lifter: lifts any slicewise CS inequality to an outer sum. -/
private theorem int_cs_lift (SA_i SB_i SAB_i : Nat → Int) :
    ∀ m, (∀ i, i < m → 0 <= SA_i i ∧ 0 <= SB_i i ∧ SAB_i i * SAB_i i <= SA_i i * SB_i i) →
    (intFinSum SAB_i m) * (intFinSum SAB_i m) <= (intFinSum SA_i m) * (intFinSum SB_i m)
  | 0, _ => by simp [intFinSum]
  | q + 1, hdom => by
    have ih := int_cs_lift SA_i SB_i SAB_i q (fun i hi => hdom i (Nat.lt_succ_of_lt hi))
    have hq := hdom q (Nat.lt_succ_self q)
    have hSA := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).1)
    have hSB := intFinSum_nonneg q (fun i hi => (hdom i (Nat.lt_succ_of_lt hi)).2.1)
    let SA := intFinSum SA_i q
    let SB := intFinSum SB_i q
    let SAB := intFinSum SAB_i q
    have ih' : SAB * SAB <= SA * SB := ih
    have hSA' : 0 <= SA := hSA
    have hSB' : 0 <= SB := hSB
    have hcr : 2 * SAB * SAB_i q <= SA * SB_i q + SA_i q * SB := by
      have hsum_nn : 0 <= SA * SB_i q + SA_i q * SB :=
        Int.add_nonneg (Int.mul_nonneg hSA' hq.2.1) (Int.mul_nonneg hq.1 hSB')
      by_cases hneg : 2 * SAB * SAB_i q <= 0
      · omega
      · have hsq_le : (2 * SAB * SAB_i q) * (2 * SAB * SAB_i q) <=
            (SA * SB_i q + SA_i q * SB) * (SA * SB_i q + SA_i q * SB) := by
          have hprod : (SAB * SAB) * (SAB_i q * SAB_i q) <= (SA * SB) * (SA_i q * SB_i q) :=
            Int.mul_le_mul ih' hq.2.2 (int_sq_nonneg _) (Int.mul_nonneg hSA' hSB')
          have hdiff := int_sq_nonneg (SA * SB_i q - SA_i q * SB)
          have hid : (SA * SB_i q + SA_i q * SB) * (SA * SB_i q + SA_i q * SB) -
                     (2 * SAB * SAB_i q) * (2 * SAB * SAB_i q) =
                     (SA * SB_i q - SA_i q * SB) * (SA * SB_i q - SA_i q * SB) +
                     4 * ((SA * SB) * (SA_i q * SB_i q) - (SAB * SAB) * (SAB_i q * SAB_i q)) := by
            grind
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
               (SA * SB_i q + SA_i q * SB - 2 * SAB * SAB_i q) := by
      grind
    omega

theorem int_cauchy_schwarz_2d (a b : Nat → Nat → Int) (m k : Nat) :
    let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
    S * S <= (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
             (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  dsimp only
  exact int_cs_lift
    (fun i => intFinSum (fun j => a i j * a i j) k)
    (fun i => intFinSum (fun j => b i j * b i j) k)
    (fun i => intFinSum (fun j => a i j * b i j) k)
    m (fun i _ => ⟨intFinSum_nonneg k (fun _ _ => int_sq_nonneg _),
                   intFinSum_nonneg k (fun _ _ => int_sq_nonneg _),
                   int_cauchy_schwarz (a i) (b i) k⟩)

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

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def f7Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (7 - x % 7) % 7 + 7 * f7Neg n (x / 7)

def f7Sub (n x y : Nat) : Nat := f7Add n x (f7Neg n y)

def f7Scale : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, x => (c * (x % 7)) % 7 + 7 * f7Scale n c (x / 7)

theorem f7Add_lt : ∀ n x y, f7Add n x y < 7 ^ n
  | 0, _, _ => by simp [f7Add]
  | n + 1, x, y => by
    simp only [f7Add, Nat.pow_succ]
    have hlt := f7Add_lt n (x / 7) (y / 7)
    omega

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add]
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem f7Add_zero_right : ∀ n x, x < 7 ^ n → f7Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f7Add]
    omega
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

theorem f7Scale_zero_x : ∀ n c, f7Scale n c 0 = 0
  | 0, _ => rfl
  | n + 1, c => by simp [f7Scale, f7Scale_zero_x n c]

theorem f7Scale_one : ∀ n x, x < 7 ^ n → f7Scale n 1 x = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f7Scale]
    omega
  | n + 1, x, hx => by
    simp only [f7Scale, Nat.one_mul, Nat.mod_mod]
    rw [f7Scale_one n (x / 7) (by rw [Nat.pow_succ] at hx; omega)]
    omega

theorem f7Scale_add : ∀ n c x y, f7Scale n c (f7Add n x y) = f7Add n (f7Scale n c x) (f7Scale n c y)
  | 0, _, _, _ => rfl
  | n + 1, c, x, y => by
    simp only [f7Scale, f7Add]
    have hm1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd1 : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    have hm2 : ((c * (x % 7)) % 7 + 7 * f7Scale n c (x / 7)) % 7 = (c * (x % 7)) % 7 := by omega
    have hd2 : ((c * (x % 7)) % 7 + 7 * f7Scale n c (x / 7)) / 7 = f7Scale n c (x / 7) := by omega
    have hm3 : ((c * (y % 7)) % 7 + 7 * f7Scale n c (y / 7)) % 7 = (c * (y % 7)) % 7 := by omega
    have hd3 : ((c * (y % 7)) % 7 + 7 * f7Scale n c (y / 7)) / 7 = f7Scale n c (y / 7) := by omega
    rw [hm1, hd1, hm2, hd2, hm3, hd3, f7Scale_add n c (x / 7) (y / 7)]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem f7Scale_add_coeff :
    ∀ n c1 c2 x, f7Scale n (c1 + c2) x = f7Add n (f7Scale n c1 x) (f7Scale n c2 x)
  | 0, _, _, _ => rfl
  | n + 1, c1, c2, x => by
    simp only [f7Scale, f7Add]
    have hm1 : ((c1 * (x % 7)) % 7 + 7 * f7Scale n c1 (x / 7)) % 7 = (c1 * (x % 7)) % 7 := by omega
    have hd1 : ((c1 * (x % 7)) % 7 + 7 * f7Scale n c1 (x / 7)) / 7 = f7Scale n c1 (x / 7) := by omega
    have hm2 : ((c2 * (x % 7)) % 7 + 7 * f7Scale n c2 (x / 7)) % 7 = (c2 * (x % 7)) % 7 := by omega
    have hd2 : ((c2 * (x % 7)) % 7 + 7 * f7Scale n c2 (x / 7)) / 7 = f7Scale n c2 (x / 7) := by omega
    rw [hm1, hd1, hm2, hd2, f7Scale_add_coeff n c1 c2 (x / 7)]
    congr 1
    rw [Nat.add_mul, Nat.add_mod]

theorem intFinSum_f7Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f7Add n x t)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f, t => by simp [intFinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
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
    have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨
              t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    change intFinSum (fun r => S ((r + t % 7) % 7)) 7 = intFinSum S 7
    match ht with
    | Or.inl h0 => simp [h0, intFinSum]
    | Or.inr (Or.inl h1) => simp [h1, intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h2)) => simp [h2, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => simp [h3, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) => simp [h4, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) => simp [h5, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) => simp [h6, intFinSum]; omega

/-- Bijective scaling invariance on `F_7^n`: for EVERY `c` with `c % 7 ≠ 0`, `∑_x f(c*x) = ∑_x f(x)`. -/
theorem intFinSum_f7Scale_eq (c : Nat) (hc : c % 7 ≠ 0) :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f7Scale n c x)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f => by simp [intFinSum, f7Scale]
  | n + 1, f => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, intFinSum_base7_split, intFinSum_base7_split]
    have hin : ∀ r, r < 7 →
        intFinSum (fun q => f (f7Scale (n + 1) c (r + 7 * q))) (7 ^ n) =
        intFinSum (fun q => f ((c * r) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hcon : ∀ q, q < 7 ^ n →
          f (f7Scale (n + 1) c (r + 7 * q)) = f ((c * r) % 7 + 7 * f7Scale n c q) := by
        intro q _
        simp only [f7Scale]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (7 ^ n) hcon]
      exact intFinSum_f7Scale_eq c hc n (fun q => f ((c * r) % 7 + 7 * q))
    rw [intFinSum_congr 7 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have hcm : c % 7 = 1 ∨ c % 7 = 2 ∨ c % 7 = 3 ∨
               c % 7 = 4 ∨ c % 7 = 5 ∨ c % 7 = 6 := by omega
    have hmod_r : ∀ r, (c * r) % 7 = ((c % 7) * r) % 7 := fun r => by
      rw [Nat.mul_mod, Nat.mul_mod (c % 7) r 7, Nat.mod_mod]
    change intFinSum (fun r => S ((c * r) % 7)) 7 = intFinSum S 7
    rw [intFinSum_congr 7 (fun r _ => by rw [hmod_r])]
    match hcm with
    | Or.inl h1 => simp [h1, intFinSum]
    | Or.inr (Or.inl h2) => simp [h2, intFinSum]; omega
    | Or.inr (Or.inr (Or.inl h3)) => simp [h3, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h4))) => simp [h4, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))) => simp [h5, intFinSum]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))) => simp [h6, intFinSum]; omega

/-! ### Part 2: Exact Gowers `U^1, U^2, U^3, U^4` Norms & 5-AP Count on `F_7^n` -/

def f7Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f7Add n x h)
def L2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (7 ^ n)
def U1_f7 (n : Nat) (f : Nat → Int) : Int := let s := intFinSum f (7 ^ n); s * s
def U2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U1_f7 n (f7Deriv n f h)) (7 ^ n)
def U3_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f7 n (f7Deriv n f h)) (7 ^ n)
def U4_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U3_f7 n (f7Deriv n f h)) (7 ^ n)

def T5_f7 (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
    f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) (7 ^ n)) (7 ^ n)

theorem L2_f7_nonneg (n : Nat) (f : Nat → Int) : 0 <= L2_f7 n f :=
  intFinSum_nonneg _ (fun _ _ => int_sq_nonneg _)

theorem U1_f7_nonneg (n : Nat) (f : Nat → Int) : 0 <= U1_f7 n f :=
  int_sq_nonneg _

theorem U2_f7_nonneg (n : Nat) (f : Nat → Int) : 0 <= U2_f7 n f :=
  intFinSum_nonneg _ (fun _ _ => U1_f7_nonneg _ _)

theorem U3_f7_nonneg (n : Nat) (f : Nat → Int) : 0 <= U3_f7 n f :=
  intFinSum_nonneg _ (fun _ _ => U2_f7_nonneg _ _)

theorem U4_f7_nonneg (n : Nat) (f : Nat → Int) : 0 <= U4_f7 n f :=
  intFinSum_nonneg _ (fun _ _ => U3_f7_nonneg _ _)

theorem U1_f7_eq_double_sum (n : Nat) (f : Nat → Int) :
    U1_f7 n f = intFinSum (fun x => intFinSum (fun h => f x * f (f7Add n x h)) (7 ^ n)) (7 ^ n) := by
  unfold U1_f7
  dsimp only
  rw [← intFinSum_mul_right]
  apply intFinSum_congr (7 ^ n)
  intro x _
  rw [← intFinSum_mul_left]
  have hc : (fun h => f x * f (f7Add n x h)) = (fun h => f x * f (f7Add n h x)) := by
    funext h
    rw [f7Add_comm]
  rw [hc, intFinSum_f7Add_eq n (fun y => f x * f y) x]

theorem U2_f7_eq_triple_sum (n : Nat) (f : Nat → Int) :
    U2_f7 n f = intFinSum (fun z => intFinSum (fun h1 => intFinSum (fun h2 =>
      f7Deriv n (f7Deriv n f h1) h2 z) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
  unfold U2_f7
  have h1 : ∀ h1, h1 < 7 ^ n → U1_f7 n (f7Deriv n f h1) =
      intFinSum (fun z => intFinSum (fun h2 => f7Deriv n (f7Deriv n f h1) h2 z) (7 ^ n)) (7 ^ n) :=
    fun h1 _ => U1_f7_eq_double_sum n (f7Deriv n f h1)
  rw [intFinSum_congr (7 ^ n) h1, intFinSum_swap]

theorem U3_f7_eq_quad_sum (n : Nat) (f : Nat → Int) :
    U3_f7 n f = intFinSum (fun z => intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
      f7Deriv n (f7Deriv n (f7Deriv n f h1) h2) h3 z) (7 ^ n)) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
  unfold U3_f7
  have h1 : ∀ h1, h1 < 7 ^ n → U2_f7 n (f7Deriv n f h1) =
      intFinSum (fun z => intFinSum (fun h2 => intFinSum (fun h3 =>
      f7Deriv n (f7Deriv n (f7Deriv n f h1) h2) h3 z) (7 ^ n)) (7 ^ n)) (7 ^ n) :=
    fun h1 _ => U2_f7_eq_triple_sum n (f7Deriv n f h1)
  rw [intFinSum_congr (7 ^ n) h1, intFinSum_swap]

theorem U4_f7_eq_quint_sum (n : Nat) (f : Nat → Int) :
    U4_f7 n f = intFinSum (fun z => intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
      intFinSum (fun h4 =>
      f7Deriv n (f7Deriv n (f7Deriv n (f7Deriv n f h1) h2) h3) h4 z) (7 ^ n)) (7 ^ n)) (7 ^ n)) (7 ^ n)) (7 ^ n) := by
  unfold U4_f7
  have h1 : ∀ h1, h1 < 7 ^ n → U3_f7 n (f7Deriv n f h1) =
      intFinSum (fun z => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
      f7Deriv n (f7Deriv n (f7Deriv n (f7Deriv n f h1) h2) h3) h4 z) (7 ^ n)) (7 ^ n)) (7 ^ n)) (7 ^ n) :=
    fun h1 _ => U3_f7_eq_quad_sum n (f7Deriv n f h1)
  rw [intFinSum_congr (7 ^ n) h1, intFinSum_swap]

private theorem natCast_seven_pow (n : Nat) : ((7 ^ n : Nat) : Int) = (7 ^ n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

theorem L2_f7_le_of_abs_le_one (n : Nat) (f : Nat → Int) (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) :
    L2_f7 n f <= (7 ^ n : Int) := by
  unfold L2_f7
  have hle := intFinSum_mono (7 ^ n) (fun x hx => int_sq_le_one (hb x hx).1 (hb x hx).2)
  rw [intFinSum_const, Int.mul_one, natCast_seven_pow] at hle
  exact hle

theorem U2_f7_sq_le_of_abs_le_one (n : Nat) (f : Nat → Int) (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) :
    U2_f7 n (fun x => f x * f x) <= (7 ^ n : Int) ^ 3 := by
  rw [U2_f7_eq_triple_sum]
  have hpt : ∀ z h1 h2, z < 7 ^ n → h1 < 7 ^ n → h2 < 7 ^ n →
      f7Deriv n (f7Deriv n (fun x => f x * f x) h1) h2 z <= 1 := by
    intro z h1 h2 hz _ _
    unfold f7Deriv
    dsimp only
    have hle1 : ∀ y, y < 7 ^ n → 0 <= f y * f y ∧ f y * f y <= 1 :=
      fun y hy => ⟨int_sq_nonneg _, int_sq_le_one (hb y hy).1 (hb y hy).2⟩
    have p1 := hle1 z hz
    have p2 := hle1 (f7Add n z h1) (f7Add_lt n _ _)
    have p3 := hle1 (f7Add n z h2) (f7Add_lt n _ _)
    have p4 := hle1 (f7Add n (f7Add n z h2) h1) (f7Add_lt n _ _)
    have m1 : (f z * f z) * (f (f7Add n z h1) * f (f7Add n z h1)) <= 1 := by
      have hm := Int.mul_le_mul p1.2 p2.2 p2.1 (by omega)
      omega
    have m2 : (f (f7Add n z h2) * f (f7Add n z h2)) *
              (f (f7Add n (f7Add n z h2) h1) * f (f7Add n (f7Add n z h2) h1)) <= 1 := by
      have hm := Int.mul_le_mul p3.2 p4.2 p4.1 (by omega)
      omega
    have m2_nn : 0 <= (f (f7Add n z h2) * f (f7Add n z h2)) *
                      (f (f7Add n (f7Add n z h2) h1) * f (f7Add n (f7Add n z h2) h1)) :=
      Int.mul_nonneg p3.1 p4.1
    have hm := Int.mul_le_mul m1 m2 m2_nn (by omega)
    omega
  have h1 := intFinSum_mono (7 ^ n) (fun z hz =>
    intFinSum_mono (7 ^ n) (fun h1 hh1 =>
      intFinSum_mono (7 ^ n) (fun h2 hh2 => hpt z h1 h2 hz hh1 hh2)))
  simp only [intFinSum_const, Int.mul_one, natCast_seven_pow] at h1
  have hp : (7 ^ n : Int) * ((7 ^ n : Int) * (7 ^ n : Int)) = (7 ^ n : Int) ^ 3 := by grind
  rw [← hp]
  exact h1

theorem U3_f7_sq_le_of_abs_le_one (n : Nat) (f : Nat → Int) (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) :
    U3_f7 n (fun x => f x * f x) <= (7 ^ n : Int) ^ 4 := by
  unfold U3_f7
  have h1 : ∀ h, h < 7 ^ n → U2_f7 n (f7Deriv n (fun x => f x * f x) h) <= (7 ^ n : Int) ^ 3 := by
    intro h _
    have hb_d : ∀ x, x < 7 ^ n → -1 <= f x * f (f7Add n x h) ∧ f x * f (f7Add n x h) <= 1 := by
      intro x hx
      have px := hb x hx
      have py := hb (f7Add n x h) (f7Add_lt n _ _)
      have hsq : (f x * f (f7Add n x h)) * (f x * f (f7Add n x h)) <= 1 := by
        have s1 := int_sq_le_one px.1 px.2
        have s2 := int_sq_le_one py.1 py.2
        have hre : (f x * f (f7Add n x h)) * (f x * f (f7Add n x h)) =
            (f x * f x) * (f (f7Add n x h) * f (f7Add n x h)) := by grind
        rw [hre]
        have hm := Int.mul_le_mul s1 s2 (int_sq_nonneg _) (by omega)
        omega
      constructor
      · by_cases hlt : f x * f (f7Add n x h) < -1
        · exfalso
          have h2 : 2 <= -(f x * f (f7Add n x h)) := by omega
          have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
          have hre : (-(f x * f (f7Add n x h))) * (-(f x * f (f7Add n x h))) =
              (f x * f (f7Add n x h)) * (f x * f (f7Add n x h)) := by grind
          omega
        · omega
      · by_cases hgt : 1 < f x * f (f7Add n x h)
        · exfalso
          have h2 : 2 <= f x * f (f7Add n x h) := by omega
          have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
          omega
        · omega
    have hcon : f7Deriv n (fun x => f x * f x) h =
        (fun x => (f x * f (f7Add n x h)) * (f x * f (f7Add n x h))) := by
      funext x
      unfold f7Deriv
      grind
    rw [hcon]
    exact U2_f7_sq_le_of_abs_le_one n (fun x => f x * f (f7Add n x h)) hb_d
  have hs := intFinSum_mono (7 ^ n) h1
  rw [intFinSum_const, natCast_seven_pow] at hs
  have hp : (7 ^ n : Int) * (7 ^ n : Int) ^ 3 = (7 ^ n : Int) ^ 4 := by grind
  rw [hp] at hs
  exact hs

/-! ### Part 3: Sharp Bound-Free 5-AP `U^4` Generalized von Neumann Theorem on `F_7^n` -/

/-- Exact 4-step Cauchy-Schwarz elimination proving the sharp bound-free 5-AP `U^4` GvN on `F_7^n`. -/
theorem f7_5ap_gvn_u4_exact (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int) :
    (T5_f7 n f0 f1 f2 f3 f4) ^ 16 <=
      (7 ^ n : Int) * (L2_f7 n f0) ^ 8 * (L2_f7 n f1) ^ 8 *
      (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 * U3_f7 n (fun x => f3 x * f3 x) * U4_f7 n f4 := by
  let M := 7 ^ n
  -- Step 1: Eliminate `f0` via CS over `x < M`, shifting `y = x + d1, h1 = d2 - d1`.
  let S1 : Int := intFinSum (fun y => intFinSum (fun h1 => intFinSum (fun d =>
    f7Deriv n f1 h1 y *
    f7Deriv n f2 (f7Scale n 2 h1) (f7Add n y d) *
    f7Deriv n f3 (f7Scale n 3 h1) (f7Add n y (f7Scale n 2 d)) *
    f7Deriv n f4 (f7Scale n 4 h1) (f7Add n y (f7Scale n 3 d))) M) M) M
  have hstep1 : T5_f7 n f0 f1 f2 f3 f4 * T5_f7 n f0 f1 f2 f3 f4 <= L2_f7 n f0 * S1 := by
    have hcs := int_cauchy_schwarz f0 (fun x => intFinSum (fun d =>
      f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
      f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M) M
    have hT_eq : T5_f7 n f0 f1 f2 f3 f4 = intFinSum (fun x => f0 x * intFinSum (fun d =>
      f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
      f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M) M := by
      unfold T5_f7
      apply intFinSum_congr M
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro d _
      grind
    rw [← hT_eq] at hcs
    have hS1_eq : intFinSum (fun x => (intFinSum (fun d =>
        f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
        f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M) *
        (intFinSum (fun d =>
        f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
        f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M)) M = S1 := by
      have hexp : ∀ x, x < M →
          (intFinSum (fun d => f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
            f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M) *
          (intFinSum (fun d => f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
            f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) M) =
          intFinSum (fun d => intFinSum (fun h1 =>
            f7Deriv n f1 h1 (f7Add n x d) *
            f7Deriv n f2 (f7Scale n 2 h1) (f7Add n (f7Add n x d) d) *
            f7Deriv n f3 (f7Scale n 3 h1) (f7Add n (f7Add n x d) (f7Scale n 2 d)) *
            f7Deriv n f4 (f7Scale n 4 h1) (f7Add n (f7Add n x d) (f7Scale n 3 d))) M) M := by
        intro x _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d hd
        rw [← intFinSum_mul_left]
        have hsh := intFinSum_f7Add_eq n (fun d2 =>
          (f1 (f7Add n x d) * f2 (f7Add n x (f7Scale n 2 d)) *
            f3 (f7Add n x (f7Scale n 3 d)) * f4 (f7Add n x (f7Scale n 4 d))) *
          (f1 (f7Add n x d2) * f2 (f7Add n x (f7Scale n 2 d2)) *
            f3 (f7Add n x (f7Scale n 3 d2)) * f4 (f7Add n x (f7Scale n 4 d2)))) d
        rw [← hsh]
        apply intFinSum_congr M
        intro h1 _
        unfold f7Deriv
        have e1 : f7Add n x (f7Add n h1 d) = f7Add n (f7Add n x d) h1 := by
          rw [f7Add_comm n h1 d, f7Add_assoc]
        have e2 : f7Add n x (f7Scale n 2 d) = f7Add n (f7Add n x d) d := by
          have hs : f7Scale n 2 d = f7Add n (f7Scale n 1 d) (f7Scale n 1 d) :=
            f7Scale_add_coeff n 1 1 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e2' : f7Add n x (f7Scale n 2 (f7Add n h1 d)) =
            f7Add n (f7Add n (f7Add n x d) d) (f7Scale n 2 h1) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 2 h1), ← f7Add_assoc, e2]
        have e3 : f7Add n x (f7Scale n 3 d) = f7Add n (f7Add n x d) (f7Scale n 2 d) := by
          have hs : f7Scale n 3 d = f7Add n (f7Scale n 1 d) (f7Scale n 2 d) :=
            f7Scale_add_coeff n 1 2 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e3' : f7Add n x (f7Scale n 3 (f7Add n h1 d)) =
            f7Add n (f7Add n (f7Add n x d) (f7Scale n 2 d)) (f7Scale n 3 h1) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 3 h1), ← f7Add_assoc, e3]
        have e4 : f7Add n x (f7Scale n 4 d) = f7Add n (f7Add n x d) (f7Scale n 3 d) := by
          have hs : f7Scale n 4 d = f7Add n (f7Scale n 1 d) (f7Scale n 3 d) :=
            f7Scale_add_coeff n 1 3 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e4' : f7Add n x (f7Scale n 4 (f7Add n h1 d)) =
            f7Add n (f7Add n (f7Add n x d) (f7Scale n 3 d)) (f7Scale n 4 h1) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 4 h1), ← f7Add_assoc, e4]
        rw [e1, e2, e2', e3, e3', e4, e4']
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsw2 : ∀ d, d < M →
          intFinSum (fun x => intFinSum (fun h1 =>
            f7Deriv n f1 h1 (f7Add n x d) * f7Deriv n f2 (f7Scale n 2 h1) (f7Add n (f7Add n x d) d) *
            f7Deriv n f3 (f7Scale n 3 h1) (f7Add n (f7Add n x d) (f7Scale n 2 d)) *
            f7Deriv n f4 (f7Scale n 4 h1) (f7Add n (f7Add n x d) (f7Scale n 3 d))) M) M =
          intFinSum (fun y => intFinSum (fun h1 =>
            f7Deriv n f1 h1 y * f7Deriv n f2 (f7Scale n 2 h1) (f7Add n y d) *
            f7Deriv n f3 (f7Scale n 3 h1) (f7Add n y (f7Scale n 2 d)) *
            f7Deriv n f4 (f7Scale n 4 h1) (f7Add n y (f7Scale n 3 d))) M) M :=
        fun d _ => intFinSum_f7Add_eq n (fun y => intFinSum (fun h1 =>
          f7Deriv n f1 h1 y * f7Deriv n f2 (f7Scale n 2 h1) (f7Add n y d) *
          f7Deriv n f3 (f7Scale n 3 h1) (f7Add n y (f7Scale n 2 d)) *
          f7Deriv n f4 (f7Scale n 4 h1) (f7Add n y (f7Scale n 3 d))) M) d
      rw [intFinSum_congr M hsw2, intFinSum_swap]
      apply intFinSum_congr M
      intro y _
      exact intFinSum_swap _ M M
    rw [hS1_eq] at hcs
    exact hcs
  -- Step 2: Eliminate `f1` via 2D CS over `(y, h1)`, shifting `z = y + d1, h2 = d2 - d1`.
  let S2 : Int := intFinSum (fun h1 => intFinSum (fun z => intFinSum (fun h2 => intFinSum (fun d =>
    f7Deriv n (f7Deriv n f2 (f7Scale n 2 h1)) h2 z *
    f7Deriv n (f7Deriv n f3 (f7Scale n 3 h1)) (f7Scale n 2 h2) (f7Add n z d) *
    f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2) (f7Add n z (f7Scale n 2 d))) M) M) M) M
  have hstep2 : S1 * S1 <= (L2_f7 n f1 * L2_f7 n f1) * S2 := by
    let a1 : Nat → Nat → Int := fun y h1 => f7Deriv n f1 h1 y
    let b1 : Nat → Nat → Int := fun y h1 => intFinSum (fun d =>
      f7Deriv n f2 (f7Scale n 2 h1) (f7Add n y d) *
      f7Deriv n f3 (f7Scale n 3 h1) (f7Add n y (f7Scale n 2 d)) *
      f7Deriv n f4 (f7Scale n 4 h1) (f7Add n y (f7Scale n 3 d))) M
    have hcs := int_cauchy_schwarz_2d a1 b1 M M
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
    have hA1_eq : intFinSum (fun y => intFinSum (fun h1 => a1 y h1 * a1 y h1) M) M =
        L2_f7 n f1 * L2_f7 n f1 := by
      unfold a1 f7Deriv L2_f7
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro y _
      have hc : ∀ h1, h1 < M → (f1 y * f1 (f7Add n y h1)) * (f1 y * f1 (f7Add n y h1)) =
                               (f1 y * f1 y) * (f1 (f7Add n h1 y) * f1 (f7Add n h1 y)) :=
        fun h1 _ => by
          rw [f7Add_comm]
          grind
      rw [intFinSum_congr M hc, intFinSum_mul_left, intFinSum_f7Add_eq n (fun u => f1 u * f1 u) y]
    have hB1_eq : intFinSum (fun y => intFinSum (fun h1 => b1 y h1 * b1 y h1) M) M = S2 := by
      rw [intFinSum_swap]
      unfold S2
      apply intFinSum_congr M
      intro h1 _
      let g2 := f7Deriv n f2 (f7Scale n 2 h1)
      let g3 := f7Deriv n f3 (f7Scale n 3 h1)
      let g4 := f7Deriv n f4 (f7Scale n 4 h1)
      have hexp : ∀ y, y < M → b1 y h1 * b1 y h1 = intFinSum (fun d => intFinSum (fun h2 =>
          f7Deriv n g2 h2 (f7Add n y d) *
          f7Deriv n g3 (f7Scale n 2 h2) (f7Add n (f7Add n y d) d) *
          f7Deriv n g4 (f7Scale n 3 h2) (f7Add n (f7Add n y d) (f7Scale n 2 d))) M) M := by
        intro y _
        unfold b1
        change (intFinSum (fun d => g2 (f7Add n y d) * g3 (f7Add n y (f7Scale n 2 d)) *
          g4 (f7Add n y (f7Scale n 3 d))) M) * _ = _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d hd
        rw [← intFinSum_mul_left]
        have hsh := intFinSum_f7Add_eq n (fun d2 =>
          (g2 (f7Add n y d) * g3 (f7Add n y (f7Scale n 2 d)) * g4 (f7Add n y (f7Scale n 3 d))) *
          (g2 (f7Add n y d2) * g3 (f7Add n y (f7Scale n 2 d2)) * g4 (f7Add n y (f7Scale n 3 d2)))) d
        rw [← hsh]
        apply intFinSum_congr M
        intro h2 _
        unfold f7Deriv
        have e1 : f7Add n y (f7Add n h2 d) = f7Add n (f7Add n y d) h2 := by
          rw [f7Add_comm n h2 d, f7Add_assoc]
        have e2 : f7Add n y (f7Scale n 2 d) = f7Add n (f7Add n y d) d := by
          have hs : f7Scale n 2 d = f7Add n (f7Scale n 1 d) (f7Scale n 1 d) :=
            f7Scale_add_coeff n 1 1 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e2' : f7Add n y (f7Scale n 2 (f7Add n h2 d)) =
            f7Add n (f7Add n (f7Add n y d) d) (f7Scale n 2 h2) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 2 h2), ← f7Add_assoc, e2]
        have e3 : f7Add n y (f7Scale n 3 d) = f7Add n (f7Add n y d) (f7Scale n 2 d) := by
          have hs : f7Scale n 3 d = f7Add n (f7Scale n 1 d) (f7Scale n 2 d) :=
            f7Scale_add_coeff n 1 2 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e3' : f7Add n y (f7Scale n 3 (f7Add n h2 d)) =
            f7Add n (f7Add n (f7Add n y d) (f7Scale n 2 d)) (f7Scale n 3 h2) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 3 h2), ← f7Add_assoc, e3]
        rw [e1, e2, e2', e3, e3']
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsh_y : ∀ d, d < M →
          intFinSum (fun y => intFinSum (fun h2 => f7Deriv n g2 h2 (f7Add n y d) *
            f7Deriv n g3 (f7Scale n 2 h2) (f7Add n (f7Add n y d) d) *
            f7Deriv n g4 (f7Scale n 3 h2) (f7Add n (f7Add n y d) (f7Scale n 2 d))) M) M =
          intFinSum (fun z => intFinSum (fun h2 => f7Deriv n g2 h2 z *
            f7Deriv n g3 (f7Scale n 2 h2) (f7Add n z d) *
            f7Deriv n g4 (f7Scale n 3 h2) (f7Add n z (f7Scale n 2 d))) M) M :=
        fun d _ => intFinSum_f7Add_eq n (fun z => intFinSum (fun h2 => f7Deriv n g2 h2 z *
            f7Deriv n g3 (f7Scale n 2 h2) (f7Add n z d) *
            f7Deriv n g4 (f7Scale n 3 h2) (f7Add n z (f7Scale n 2 d))) M) d
      rw [intFinSum_congr M hsh_y, intFinSum_swap]
      apply intFinSum_congr M
      intro z _
      exact intFinSum_swap _ M M
    rw [← hS1_rew, hA1_eq, hB1_eq] at hcs
    exact hcs
  -- Step 3: Eliminate `f2` via 3D CS over `(h1, z, h2)`, shifting `w = z + d1, h3 = d2 - d1`.
  let S3 : Int := intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun w =>
    intFinSum (fun h3 => intFinSum (fun d =>
      f7Deriv n (f7Deriv n (f7Deriv n f3 (f7Scale n 3 h1)) (f7Scale n 2 h2)) h3 w *
      f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2)) (f7Scale n 2 h3) (f7Add n w d)) M) M) M) M) M
  have hstep3 : S2 * S2 <= U2_f7 n (fun x => f2 x * f2 x) * S3 := by
    let A2 : Nat → Nat → Nat → Int := fun h1 z h2 => f7Deriv n (f7Deriv n f2 (f7Scale n 2 h1)) h2 z
    let B2 : Nat → Nat → Nat → Int := fun h1 z h2 => intFinSum (fun d =>
      f7Deriv n (f7Deriv n f3 (f7Scale n 3 h1)) (f7Scale n 2 h2) (f7Add n z d) *
      f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2) (f7Add n z (f7Scale n 2 d))) M
    have hcs := int_cs_lift
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * A2 h1 z h2) M) M)
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M) M)
      (fun h1 => intFinSum (fun z => intFinSum (fun h2 => A2 h1 z h2 * B2 h1 z h2) M) M)
      M (fun h1 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                      intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                      int_cauchy_schwarz_2d (A2 h1) (B2 h1) M M⟩)
    have hS2_rew : S2 = intFinSum (fun h1 => intFinSum (fun z =>
        intFinSum (fun h2 => A2 h1 z h2 * B2 h1 z h2) M) M) M := by
      unfold S2 A2 B2
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro z _
      apply intFinSum_congr M
      intro h2 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro d _
      grind
    have hA2_eq : intFinSum (fun h1 => intFinSum (fun z =>
        intFinSum (fun h2 => A2 h1 z h2 * A2 h1 z h2) M) M) M =
        U2_f7 n (fun x => f2 x * f2 x) := by
      rw [U2_f7_eq_triple_sum, intFinSum_swap]
      apply intFinSum_congr M
      intro z _
      have hsc := intFinSum_f7Scale_eq 2 (by decide) n (fun u => intFinSum (fun h2 =>
        f7Deriv n (f7Deriv n (fun x => f2 x * f2 x) u) h2 z) M)
      rw [← hsc]
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro h2 _
      unfold A2 f7Deriv
      grind
    have hB2_eq : intFinSum (fun h1 => intFinSum (fun z =>
        intFinSum (fun h2 => B2 h1 z h2 * B2 h1 z h2) M) M) M = S3 := by
      unfold S3
      apply intFinSum_congr M
      intro h1 _
      rw [intFinSum_swap]
      apply intFinSum_congr M
      intro h2 _
      let g3 := f7Deriv n (f7Deriv n f3 (f7Scale n 3 h1)) (f7Scale n 2 h2)
      let g4 := f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2)
      have hexp : ∀ z, z < M → B2 h1 z h2 * B2 h1 z h2 = intFinSum (fun d => intFinSum (fun h3 =>
          f7Deriv n g3 h3 (f7Add n z d) *
          f7Deriv n g4 (f7Scale n 2 h3) (f7Add n (f7Add n z d) d)) M) M := by
        intro z _
        unfold B2
        change (intFinSum (fun d => g3 (f7Add n z d) * g4 (f7Add n z (f7Scale n 2 d))) M) * _ = _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d hd
        rw [← intFinSum_mul_left]
        have hsh := intFinSum_f7Add_eq n (fun d2 =>
          (g3 (f7Add n z d) * g4 (f7Add n z (f7Scale n 2 d))) *
          (g3 (f7Add n z d2) * g4 (f7Add n z (f7Scale n 2 d2)))) d
        rw [← hsh]
        apply intFinSum_congr M
        intro h3 _
        unfold f7Deriv
        have e1 : f7Add n z (f7Add n h3 d) = f7Add n (f7Add n z d) h3 := by
          rw [f7Add_comm n h3 d, f7Add_assoc]
        have e2 : f7Add n z (f7Scale n 2 d) = f7Add n (f7Add n z d) d := by
          have hs : f7Scale n 2 d = f7Add n (f7Scale n 1 d) (f7Scale n 1 d) :=
            f7Scale_add_coeff n 1 1 d
          rw [hs, f7Scale_one n d hd, f7Add_assoc]
        have e2' : f7Add n z (f7Scale n 2 (f7Add n h3 d)) =
            f7Add n (f7Add n (f7Add n z d) d) (f7Scale n 2 h3) := by
          rw [f7Scale_add, f7Add_comm n (f7Scale n 2 h3), ← f7Add_assoc, e2]
        rw [e1, e2, e2']
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsh_z : ∀ d, d < M →
          intFinSum (fun z => intFinSum (fun h3 => f7Deriv n g3 h3 (f7Add n z d) *
            f7Deriv n g4 (f7Scale n 2 h3) (f7Add n (f7Add n z d) d)) M) M =
          intFinSum (fun w => intFinSum (fun h3 => f7Deriv n g3 h3 w *
            f7Deriv n g4 (f7Scale n 2 h3) (f7Add n w d)) M) M :=
        fun d _ => intFinSum_f7Add_eq n (fun w => intFinSum (fun h3 => f7Deriv n g3 h3 w *
            f7Deriv n g4 (f7Scale n 2 h3) (f7Add n w d)) M) d
      rw [intFinSum_congr M hsh_z, intFinSum_swap]
      apply intFinSum_congr M
      intro w _
      exact intFinSum_swap _ M M
    rw [← hS2_rew, hA2_eq, hB2_eq] at hcs
    exact hcs
  -- Step 4: Eliminate `f3` via 4D CS over `(h1, h2, w, h3)` -> `U3(f3^2) * (M * U4(f4))`.
  have hstep4 : S3 * S3 <= U3_f7 n (fun x => f3 x * f3 x) * ((7 ^ n : Int) * U4_f7 n f4) := by
    let A3 : Nat → Nat → Nat → Nat → Int := fun h1 h2 w h3 =>
      f7Deriv n (f7Deriv n (f7Deriv n f3 (f7Scale n 3 h1)) (f7Scale n 2 h2)) h3 w
    let B3 : Nat → Nat → Nat → Nat → Int := fun h1 h2 w h3 =>
      intFinSum (fun d => f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2))
        (f7Scale n 2 h3) (f7Add n w d)) M
    have hcs := int_cs_lift
      (fun h1 => intFinSum (fun h2 => intFinSum (fun w => intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M)
      (fun h1 => intFinSum (fun h2 => intFinSum (fun w => intFinSum (fun h3 => B3 h1 h2 w h3 * B3 h1 h2 w h3) M) M) M)
      (fun h1 => intFinSum (fun h2 => intFinSum (fun w => intFinSum (fun h3 => A3 h1 h2 w h3 * B3 h1 h2 w h3) M) M) M)
      M (fun h1 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                      intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _))),
                      int_cs_lift
                        (fun h2 => intFinSum (fun w => intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M)
                        (fun h2 => intFinSum (fun w => intFinSum (fun h3 => B3 h1 h2 w h3 * B3 h1 h2 w h3) M) M)
                        (fun h2 => intFinSum (fun w => intFinSum (fun h3 => A3 h1 h2 w h3 * B3 h1 h2 w h3) M) M)
                        M (fun h2 _ => ⟨intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                        intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => int_sq_nonneg _)),
                                        int_cauchy_schwarz_2d (A3 h1 h2) (B3 h1 h2) M M⟩)⟩)
    have hS3_rew : S3 = intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun w =>
        intFinSum (fun h3 => A3 h1 h2 w h3 * B3 h1 h2 w h3) M) M) M) M := by
      unfold S3 A3 B3
      apply intFinSum_congr M
      intro h1 _
      apply intFinSum_congr M
      intro h2 _
      apply intFinSum_congr M
      intro w _
      apply intFinSum_congr M
      intro h3 _
      rw [← intFinSum_mul_left]
    have hA3_eq : intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun w =>
        intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M) M =
        U3_f7 n (fun x => f3 x * f3 x) := by
      rw [U3_f7_eq_quad_sum]
      have hsw1 : intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun w =>
          intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M) M =
          intFinSum (fun w => intFinSum (fun h1 => intFinSum (fun h2 =>
          intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M) M := by
        have h1 : ∀ h1, h1 < M → intFinSum (fun h2 => intFinSum (fun w =>
            intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M =
            intFinSum (fun w => intFinSum (fun h2 =>
            intFinSum (fun h3 => A3 h1 h2 w h3 * A3 h1 h2 w h3) M) M) M :=
          fun h1 _ => intFinSum_swap _ M M
        rw [intFinSum_congr M h1, intFinSum_swap]
      rw [hsw1]
      apply intFinSum_congr M
      intro w _
      have hsc1 := intFinSum_f7Scale_eq 3 (by decide) n (fun u1 => intFinSum (fun u2 =>
        intFinSum (fun h3 => f7Deriv n (f7Deriv n (f7Deriv n (fun x => f3 x * f3 x) u1) u2) h3 w) M) M)
      rw [← hsc1]
      apply intFinSum_congr M
      intro h1 _
      have hsc2 := intFinSum_f7Scale_eq 2 (by decide) n (fun u2 =>
        intFinSum (fun h3 => f7Deriv n (f7Deriv n (f7Deriv n (fun x => f3 x * f3 x) (f7Scale n 3 h1)) u2) h3 w) M)
      rw [← hsc2]
      apply intFinSum_congr M
      intro h2 _
      apply intFinSum_congr M
      intro h3 _
      unfold A3 f7Deriv
      grind
    have hB3_eq : intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun w =>
        intFinSum (fun h3 => B3 h1 h2 w h3 * B3 h1 h2 w h3) M) M) M) M =
        (7 ^ n : Int) * U4_f7 n f4 := by
      have hconst_w : ∀ h1 h2 w h3, h1 < M → h2 < M → w < M → h3 < M →
          B3 h1 h2 w h3 * B3 h1 h2 w h3 =
          U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2)) (f7Scale n 2 h3)) := by
        intro h1 h2 w h3 _ _ _ _
        unfold B3 U1_f7
        dsimp only
        have hsh : intFinSum (fun d => f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2))
            (f7Scale n 2 h3) (f7Add n w d)) M =
            intFinSum (fun y => f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2))
            (f7Scale n 2 h3) y) M := by
          have hc : ∀ d, d < M →
              f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2))
                (f7Scale n 2 h3) (f7Add n w d) =
              f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2))
                (f7Scale n 2 h3) (f7Add n d w) :=
            fun d _ => by rw [f7Add_comm]
          rw [intFinSum_congr M hc, intFinSum_f7Add_eq]
        rw [hsh]
      have hpull : ∀ h1, h1 < M →
          intFinSum (fun h2 => intFinSum (fun w => intFinSum (fun h3 => B3 h1 h2 w h3 * B3 h1 h2 w h3) M) M) M =
          (7 ^ n : Int) * intFinSum (fun h2 => intFinSum (fun h3 =>
            U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2)) (f7Scale n 2 h3))) M) M := by
        intro h1 hh1
        rw [← intFinSum_mul_left]
        apply intFinSum_congr M
        intro h2 hh2
        have hw_c : ∀ w, w < M → intFinSum (fun h3 => B3 h1 h2 w h3 * B3 h1 h2 w h3) M =
            intFinSum (fun h3 => U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1))
              (f7Scale n 3 h2)) (f7Scale n 2 h3))) M :=
          fun w hw => intFinSum_congr M (fun h3 hh3 => hconst_w h1 h2 w h3 hh1 hh2 hw hh3)
        rw [intFinSum_congr M hw_c, intFinSum_const, natCast_seven_pow]
      rw [intFinSum_congr M hpull, intFinSum_mul_left]
      congr 1
      unfold U4_f7 U3_f7 U2_f7
      have hsc1 := intFinSum_f7Scale_eq 4 (by decide) n (fun u1 => intFinSum (fun u2 =>
        intFinSum (fun u3 => U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 u1) u2) u3)) M) M)
      rw [← hsc1]
      apply intFinSum_congr M
      intro h1 _
      have hsc2 := intFinSum_f7Scale_eq 3 (by decide) n (fun u2 =>
        intFinSum (fun u3 => U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) u2) u3)) M)
      rw [← hsc2]
      apply intFinSum_congr M
      intro h2 _
      have hsc3 := intFinSum_f7Scale_eq 2 (by decide) n (fun u3 =>
        U1_f7 n (f7Deriv n (f7Deriv n (f7Deriv n f4 (f7Scale n 4 h1)) (f7Scale n 3 h2)) u3))
      rw [← hsc3]
    rw [← hS3_rew, hA3_eq, hB3_eq] at hcs
    exact hcs
  -- Combine Steps 1 -> 2 -> 3 -> 4 cleanly via repeated squaring of nonnegative LHS.
  let T := T5_f7 n f0 f1 f2 f3 f4
  let L0 := L2_f7 n f0
  let L1 := L2_f7 n f1
  let U2_2 := U2_f7 n (fun x => f2 x * f2 x)
  let U3_3 := U3_f7 n (fun x => f3 x * f3 x)
  let U4_4 := U4_f7 n f4
  have h12 : (T * T) * (T * T) <= ((L0 * L0) * (L1 * L1)) * S2 := by
    have hsq1 : (T * T) * (T * T) <= (L0 * S1) * (L0 * S1) :=
      int_sq_le_sq (int_sq_nonneg T) hstep1
    have hre1 : (L0 * S1) * (L0 * S1) = (L0 * L0) * (S1 * S1) := by grind
    rw [hre1] at hsq1
    have hm2 := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg L0)
    have hre2 : (L0 * L0) * ((L1 * L1) * S2) = ((L0 * L0) * (L1 * L1)) * S2 := by grind
    rw [hre2] at hm2
    exact Int.le_trans hsq1 hm2
  have h123 : ((T * T) * (T * T)) * ((T * T) * (T * T)) <=
      (((L0 * L0) * (L1 * L1)) * ((L0 * L0) * (L1 * L1)) * U2_2) * S3 := by
    have hsq2 : ((T * T) * (T * T)) * ((T * T) * (T * T)) <=
        (((L0 * L0) * (L1 * L1)) * S2) * (((L0 * L0) * (L1 * L1)) * S2) :=
      int_sq_le_sq (int_sq_nonneg (T * T)) h12
    have hre3 : (((L0 * L0) * (L1 * L1)) * S2) * (((L0 * L0) * (L1 * L1)) * S2) =
        (((L0 * L0) * (L1 * L1)) * ((L0 * L0) * (L1 * L1))) * (S2 * S2) := by grind
    rw [hre3] at hsq2
    have hm3 := Int.mul_le_mul_of_nonneg_left hstep3 (int_sq_nonneg ((L0 * L0) * (L1 * L1)))
    have hre4 : (((L0 * L0) * (L1 * L1)) * ((L0 * L0) * (L1 * L1))) * (U2_2 * S3) =
        (((L0 * L0) * (L1 * L1)) * ((L0 * L0) * (L1 * L1)) * U2_2) * S3 := by grind
    rw [hre4] at hm3
    exact Int.le_trans hsq2 hm3
  let C3 := ((L0 * L0) * (L1 * L1)) * ((L0 * L0) * (L1 * L1)) * U2_2
  have h1234 : (((T * T) * (T * T)) * ((T * T) * (T * T))) *
               (((T * T) * (T * T)) * ((T * T) * (T * T))) <=
      (C3 * C3) * (U3_3 * ((7 ^ n : Int) * U4_4)) := by
    have hsq3 : (((T * T) * (T * T)) * ((T * T) * (T * T))) *
                (((T * T) * (T * T)) * ((T * T) * (T * T))) <=
                (C3 * S3) * (C3 * S3) :=
      int_sq_le_sq (int_sq_nonneg ((T * T) * (T * T))) h123
    have hre5 : (C3 * S3) * (C3 * S3) = (C3 * C3) * (S3 * S3) := by grind
    rw [hre5] at hsq3
    have hm4 := Int.mul_le_mul_of_nonneg_left hstep4 (int_sq_nonneg C3)
    exact Int.le_trans hsq3 hm4
  have hpowL : T ^ 16 = (((T * T) * (T * T)) * ((T * T) * (T * T))) *
                        (((T * T) * (T * T)) * ((T * T) * (T * T))) := by grind
  have hpowR : (C3 * C3) * (U3_3 * ((7 ^ n : Int) * U4_4)) =
      (7 ^ n : Int) * L0 ^ 8 * L1 ^ 8 * U2_2 ^ 2 * U3_3 * U4_4 := by
    dsimp only [C3]
    grind
  change T ^ 16 <= (7 ^ n : Int) * L0 ^ 8 * L1 ^ 8 * U2_2 ^ 2 * U3_3 * U4_4
  rw [hpowL, ← hpowR]
  exact h1234

/-! ### Part 4: 1-Bounded 5-AP `U^4` Control Corollary, Sharpness & Nonvacuity -/

private theorem int_pow_le_pow {a b : Int} (ha : 0 <= a) (hab : a <= b) :
    ∀ k : Nat, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := int_pow_le_pow ha hab k
    have hak : 0 <= a ^ k := by
      clear ih hab
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Int.pow_succ]
        exact Int.mul_nonneg ihr ha
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih hab ha (Int.le_trans hak ih)

/-- **1-Bounded 5-AP `U^4` Generalized von Neumann on `F_7^n` (exact constant 1):**
    Whenever `f0, f1, f2, f3` take values in `[-1, 1]` on `F_7^n`, for ANY `f4 : Nat → Int`,
    `(T5_f7 n f0 f1 f2 f3 f4) ^ 16 <= (7 ^ n : Int) ^ 27 * U4_f7 n f4`,
    corresponding to normalized `|Λ_5(f0, f1, f2, f3, f4)| <= ‖f4‖_{U^4}`. -/
theorem f7_5ap_gvn_u4_bounded (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int)
    (hb0 : ∀ x, x < 7 ^ n → -1 <= f0 x ∧ f0 x <= 1)
    (hb1 : ∀ x, x < 7 ^ n → -1 <= f1 x ∧ f1 x <= 1)
    (hb2 : ∀ x, x < 7 ^ n → -1 <= f2 x ∧ f2 x <= 1)
    (hb3 : ∀ x, x < 7 ^ n → -1 <= f3 x ∧ f3 x <= 1) :
    (T5_f7 n f0 f1 f2 f3 f4) ^ 16 <= (7 ^ n : Int) ^ 27 * U4_f7 n f4 := by
  have hex := f7_5ap_gvn_u4_exact n f0 f1 f2 f3 f4
  let M : Int := (7 ^ n : Int)
  have hM : 0 <= M := by
    change 0 <= (7 ^ n : Int)
    rw [← natCast_seven_pow]
    exact Int.natCast_nonneg (7 ^ n)
  have h0_le : (L2_f7 n f0) ^ 8 <= M ^ 8 :=
    int_pow_le_pow (L2_f7_nonneg n f0) (L2_f7_le_of_abs_le_one n f0 hb0) 8
  have h1_le : (L2_f7 n f1) ^ 8 <= M ^ 8 :=
    int_pow_le_pow (L2_f7_nonneg n f1) (L2_f7_le_of_abs_le_one n f1 hb1) 8
  have h2_le : (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 <= (M ^ 3) ^ 2 :=
    int_pow_le_pow (U2_f7_nonneg n _) (U2_f7_sq_le_of_abs_le_one n f2 hb2) 2
  have h3_le : U3_f7 n (fun x => f3 x * f3 x) <= M ^ 4 :=
    U3_f7_sq_le_of_abs_le_one n f3 hb3
  have h0_nn : 0 <= (L2_f7 n f0) ^ 8 := by
    have hre : (L2_f7 n f0) ^ 8 = ((L2_f7 n f0) ^ 4) * ((L2_f7 n f0) ^ 4) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have h1_nn : 0 <= (L2_f7 n f1) ^ 8 := by
    have hre : (L2_f7 n f1) ^ 8 = ((L2_f7 n f1) ^ 4) * ((L2_f7 n f1) ^ 4) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have h2_nn : 0 <= (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 := by
    have hre : (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 =
        U2_f7 n (fun x => f2 x * f2 x) * U2_f7 n (fun x => f2 x * f2 x) := by grind
    rw [hre]
    exact int_sq_nonneg _
  have h3_nn : 0 <= U3_f7 n (fun x => f3 x * f3 x) := U3_f7_nonneg n _
  have h4_nn : 0 <= U4_f7 n f4 := U4_f7_nonneg n f4
  have hM0 : M * (L2_f7 n f0) ^ 8 <= M * M ^ 8 :=
    Int.mul_le_mul_of_nonneg_left h0_le hM
  have hM0_nn : 0 <= M * M ^ 8 := Int.le_trans (Int.mul_nonneg hM h0_nn) hM0
  have hM01 : M * (L2_f7 n f0) ^ 8 * (L2_f7 n f1) ^ 8 <= (M * M ^ 8) * M ^ 8 :=
    Int.mul_le_mul hM0 h1_le h1_nn hM0_nn
  have hM01_nn : 0 <= (M * M ^ 8) * M ^ 8 :=
    Int.le_trans (Int.mul_nonneg (Int.mul_nonneg hM h0_nn) h1_nn) hM01
  have hM012 : M * (L2_f7 n f0) ^ 8 * (L2_f7 n f1) ^ 8 *
      (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 <= ((M * M ^ 8) * M ^ 8) * (M ^ 3) ^ 2 :=
    Int.mul_le_mul hM01 h2_le h2_nn hM01_nn
  have hM012_nn : 0 <= ((M * M ^ 8) * M ^ 8) * (M ^ 3) ^ 2 :=
    Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hM h0_nn) h1_nn) h2_nn) hM012
  have hM0123 : M * (L2_f7 n f0) ^ 8 * (L2_f7 n f1) ^ 8 *
      (U2_f7 n (fun x => f2 x * f2 x)) ^ 2 * U3_f7 n (fun x => f3 x * f3 x) <=
      (((M * M ^ 8) * M ^ 8) * (M ^ 3) ^ 2) * M ^ 4 :=
    Int.mul_le_mul hM012 h3_le h3_nn hM012_nn
  have hpow27 : (((M * M ^ 8) * M ^ 8) * (M ^ 3) ^ 2) * M ^ 4 = M ^ 27 := by grind
  rw [hpow27] at hM0123
  have hfin := Int.mul_le_mul_of_nonneg_right hM0123 h4_nn
  exact Int.le_trans hex hfin

/-- Exact sharpness of `f7_5ap_gvn_u4_exact`: equality is attained at the constant-1 function
    for every dimension `n : Nat`. -/
theorem f7_5ap_gvn_u4_exact_attained (n : Nat) :
    let ones : Nat → Int := fun _ => 1
    (T5_f7 n ones ones ones ones ones) ^ 16 =
      (7 ^ n : Int) * (L2_f7 n ones) ^ 8 * (L2_f7 n ones) ^ 8 *
      (U2_f7 n (fun x => ones x * ones x)) ^ 2 *
      U3_f7 n (fun x => ones x * ones x) * U4_f7 n ones := by
  dsimp only
  have hT5 : T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
      (7 ^ n : Int) ^ 2 := by
    unfold T5_f7
    simp only [Int.mul_one, intFinSum_const, natCast_seven_pow]
    grind
  have hL2 : L2_f7 n (fun _ => 1) = (7 ^ n : Int) := by
    unfold L2_f7
    simp only [Int.mul_one, intFinSum_const, natCast_seven_pow]
  have hU1 : U1_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 2 := by
    unfold U1_f7
    simp only [intFinSum_const, Int.mul_one, natCast_seven_pow]
    grind
  have hU2 : U2_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 3 := by
    unfold U2_f7
    have hd : ∀ h, f7Deriv n (fun _ => (1 : Int)) h = fun _ => 1 := fun h => by
      funext x
      unfold f7Deriv
      simp
    simp only [hd, hU1, intFinSum_const, natCast_seven_pow]
    grind
  have hU3 : U3_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 4 := by
    unfold U3_f7
    have hd : ∀ h, f7Deriv n (fun _ => (1 : Int)) h = fun _ => 1 := fun h => by
      funext x
      unfold f7Deriv
      simp
    simp only [hd, hU2, intFinSum_const, natCast_seven_pow]
    grind
  have hU4 : U4_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 5 := by
    unfold U4_f7
    have hd : ∀ h, f7Deriv n (fun _ => (1 : Int)) h = fun _ => 1 := fun h => by
      funext x
      unfold f7Deriv
      simp
    simp only [hd, hU3, intFinSum_const, natCast_seven_pow]
    grind
  simp only [Int.mul_one, hT5, hL2, hU2, hU3, hU4]
  grind

/-- Exact sharpness and nonvacuity of `f7_5ap_gvn_u4_bounded`: for every `n : Nat`,
    there exist 1-bounded `f0, f1, f2, f3, f4` with strictly positive 5-AP count attaining
    exact equality `(T5_f7 n f0 f1 f2 f3 f4) ^ 16 = (7 ^ n : Int) ^ 27 * U4_f7 n f4`. -/
theorem nonvacuity_f7_5ap_gvn_u4_bounded (n : Nat) :
    ∃ f0 f1 f2 f3 f4 : Nat → Int,
      (∀ x, x < 7 ^ n → -1 <= f0 x ∧ f0 x <= 1) ∧
      (∀ x, x < 7 ^ n → -1 <= f1 x ∧ f1 x <= 1) ∧
      (∀ x, x < 7 ^ n → -1 <= f2 x ∧ f2 x <= 1) ∧
      (∀ x, x < 7 ^ n → -1 <= f3 x ∧ f3 x <= 1) ∧
      0 < T5_f7 n f0 f1 f2 f3 f4 ∧
      (T5_f7 n f0 f1 f2 f3 f4) ^ 16 = (7 ^ n : Int) ^ 27 * U4_f7 n f4 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ _ => ⟨by dsimp; omega, by dsimp; omega⟩,
    fun _ _ => ⟨by dsimp; omega, by dsimp; omega⟩,
    fun _ _ => ⟨by dsimp; omega, by dsimp; omega⟩,
    fun _ _ => ⟨by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
  · unfold T5_f7
    simp only [Int.mul_one, intFinSum_const]
    have hpos : (0 : Int) < ((7 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    exact Int.mul_pos hpos hpos
  · have hT5 : T5_f7 n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
        (7 ^ n : Int) ^ 2 := by
      unfold T5_f7
      simp only [Int.mul_one, intFinSum_const, natCast_seven_pow]
      grind
    have hU4 : U4_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 5 := by
      have hU1 : U1_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 2 := by
        unfold U1_f7
        simp only [intFinSum_const, Int.mul_one, natCast_seven_pow]
        grind
      have hd : ∀ h, f7Deriv n (fun _ => (1 : Int)) h = fun _ => 1 := fun h => by
        funext x
        unfold f7Deriv
        simp
      have hU2 : U2_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 3 := by
        unfold U2_f7
        simp only [hd, hU1, intFinSum_const, natCast_seven_pow]
        grind
      have hU3 : U3_f7 n (fun _ => 1) = (7 ^ n : Int) ^ 4 := by
        unfold U3_f7
        simp only [hd, hU2, intFinSum_const, natCast_seven_pow]
        grind
      unfold U4_f7
      simp only [hd, hU3, intFinSum_const, natCast_seven_pow]
      grind
    rw [hT5, hU4]
    grind

end Erdos142.F7GowersU4
