set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M053 — Exact `Z[ζ_7]` Furstenberg–Sárközy Square-Difference Bound on `F_7^n` & Peluse–Prendiville 2-Step PET Decoupling on `Z/MZ`

- **Original atlas filename:** `S3_PolySzemeredi_SquareDiff_Core.lean`
- **Namespace:** `Erdos142.S3PolySzemerediSquareDiff`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic and syntax mismatches (e.g. one-line `by ...; tac`
parsing, `Int.le_total 1` edge cases, `Int.ofNat_pos` vs `Int.natCast_pos`,
`intFinSum_swap`/`c7FinSum_swap` zero cases, nonlinear `mod 7` steps in `omega`,
and redundant post-`simp` goals in `conj_conj`). No mathematical defects were found
in any of the 71 original theorem statements. All 71 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied
by `nonvacuity_s3_furstenberg_sarkozy_f7_free_bound` exhibiting a concrete size-2
coordinatewise square-difference-free subset of `F_7^2`.

**Exact formal boundary:** This module machine-checks:
1. Exact arithmetic in the cyclotomic ring `Z[ζ_7]`, its Galois trace `tr`,
   positive-semidefinite half-trace quadratic form `galoisNorm`, Cauchy–Schwarz
   inequality `tr_mul_conj_sq_le`, and the nuclear trace bound `tr_self_mul_bound`.
2. Pure-integer `L^1`-weighted sum-of-squares bound (`int_sum_sq_le_K_sum_abs_sq`),
   1D/nD quadratic Gauss-sum norm identities on `F_7^n` (`hatMuSq7_prod_norm`),
   and the exact sharp Furstenberg–Sárközy discrepancy bound
   `7 * (T_sq7 n A - |A|^2)^2 <= |A|^2 * (7^n - |A|)^2` (`s3_furstenberg_sarkozy_f7_exact`)
   together with its square-difference-free corollary
   `7 * (|A| - 1)^2 <= (7^n - |A|)^2` (`s3_furstenberg_sarkozy_f7_free_bound`).
   Note that `sqVec7` is coordinatewise squaring `(d_0^2, ..., d_{n-1}^2)` in `F_7^n`,
   so for `n >= 1` this yields an exact constant-density bound (`|A| <= (7^n + sqrt(7))/(1 + sqrt(7))`),
   not an `o(7^n)` bound or polynomial Szemerédi bound in `Z`.
3. The exact Peluse–Prendiville 2-step PET / Van der Corput Cauchy–Schwarz
   decoupling inequality on `Z/MZ` (`s3_peluse_poly3_pet_decoupling`), eliminating
   `f0` and `f1` from `T_poly3 M f0 f1 f2`. Downstream Gowers-norm degree-lowering,
   inverse theory, and density-increment steps are external to this file.
-/

namespace Erdos142.S3PolySzemerediSquareDiff

/-! ### Part 1: Exact `Z[ζ_7]` Ring, 2-Line Nuclear Trace Identity & Pure-Int `L^1`-Weighted Sum Bound -/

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
def one  : Cyc7 := ⟨1, 0, 0, 0, 0, 0⟩
def z1   : Cyc7 := ⟨0, 1, 0, 0, 0, 0⟩
def z2   : Cyc7 := ⟨0, 0, 1, 0, 0, 0⟩
def z3   : Cyc7 := ⟨0, 0, 0, 1, 0, 0⟩
def z4   : Cyc7 := ⟨0, 0, 0, 0, 1, 0⟩
def z5   : Cyc7 := ⟨0, 0, 0, 0, 0, 1⟩
def z6   : Cyc7 := ⟨-1, -1, -1, -1, -1, -1⟩
def ofInt (c : Int) : Cyc7 := ⟨c, 0, 0, 0, 0, 0⟩

def add (u v : Cyc7) : Cyc7 :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3, u.a4 + v.a4, u.a5 + v.a5⟩

def smul (c : Int) (u : Cyc7) : Cyc7 :=
  ⟨c * u.a0, c * u.a1, c * u.a2, c * u.a3, c * u.a4, c * u.a5⟩

def mul (u v : Cyc7) : Cyc7 :=
  let c0  := u.a0 * v.a0
  let c1  := u.a0 * v.a1 + u.a1 * v.a0
  let c2  := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3  := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4  := u.a0 * v.a4 + u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1 + u.a4 * v.a0
  let c5  := u.a0 * v.a5 + u.a1 * v.a4 + u.a2 * v.a3 + u.a3 * v.a2 + u.a4 * v.a1 + u.a5 * v.a0
  let c6  := u.a1 * v.a5 + u.a2 * v.a4 + u.a3 * v.a3 + u.a4 * v.a2 + u.a5 * v.a1
  let c7  := u.a2 * v.a5 + u.a3 * v.a4 + u.a4 * v.a3 + u.a5 * v.a2
  let c8  := u.a3 * v.a5 + u.a4 * v.a4 + u.a5 * v.a3
  let c9  := u.a4 * v.a5 + u.a5 * v.a4
  let c10 := u.a5 * v.a5
  ⟨c0 + c7 - c6, c1 + c8 - c6, c2 + c9 - c6, c3 + c10 - c6, c4 - c6, c5 - c6⟩

def conj (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a1, -u.a1, u.a5 - u.a1, u.a4 - u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

def tr (u : Cyc7) : Int := 6 * u.a0 - u.a1 - u.a2 - u.a3 - u.a4 - u.a5

def galoisNorm (u : Cyc7) : Int := let p := mul u (conj u); 3 * p.a0 - p.a2 - p.a3

theorem add_zero (u : Cyc7) : add u zero = u := by cases u; simp [add, zero]
theorem zero_add (u : Cyc7) : add zero u = u := by cases u; simp [add, zero]
theorem mul_zero (u : Cyc7) : mul u zero = zero := by cases u; simp [mul, zero]
theorem zero_mul (u : Cyc7) : mul zero u = zero := by cases u; simp [mul, zero]
theorem mul_one (u : Cyc7) : mul u one = u := by cases u; simp [mul, one]
theorem one_mul (u : Cyc7) : mul one u = u := by cases u; simp [mul, one]

theorem mul_comm (u v : Cyc7) : mul u v = mul v u := by
  cases u; cases v; simp [mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc7) : mul (mul u v) w = mul u (mul v w) := by
  cases u; cases v; cases w; simp [mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc7) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc7) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc7) : conj (add u v) = add (conj u) (conj v) := by
  cases u; cases v; simp [conj, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc7) : conj (conj u) = u := by
  cases u; simp [conj]

theorem tr_add (u v : Cyc7) : tr (add u v) = tr u + tr v := by
  cases u; cases v; simp [tr, add]; omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc7) : tr (mul u (conj u)) = 2 * galoisNorm u := by
  cases u; unfold tr galoisNorm mul conj; dsimp only; grind

theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 3 * (c * c) := by
  unfold galoisNorm mul conj ofInt; dsimp only; grind

theorem galoisNorm_mul_ofInt (c : Int) (u : Cyc7) :
    galoisNorm (mul (ofInt c) u) = (c * c) * galoisNorm u := by
  cases u; unfold galoisNorm mul conj ofInt; dsimp only; grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem galoisNorm_nonneg (u : Cyc7) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 a4 a5 =>
    have s01 := int_sq_nonneg (a0 - a1)
    have s02 := int_sq_nonneg (a0 - a2)
    have s03 := int_sq_nonneg (a0 - a3)
    have s04 := int_sq_nonneg (a0 - a4)
    have s05 := int_sq_nonneg (a0 - a5)
    have s12 := int_sq_nonneg (a1 - a2)
    have s13 := int_sq_nonneg (a1 - a3)
    have s14 := int_sq_nonneg (a1 - a4)
    have s15 := int_sq_nonneg (a1 - a5)
    have s23 := int_sq_nonneg (a2 - a3)
    have s24 := int_sq_nonneg (a2 - a4)
    have s25 := int_sq_nonneg (a2 - a5)
    have s34 := int_sq_nonneg (a3 - a4)
    have s35 := int_sq_nonneg (a3 - a5)
    have s45 := int_sq_nonneg (a4 - a5)
    have s0 := int_sq_nonneg a0
    have s1 := int_sq_nonneg a1
    have s2 := int_sq_nonneg a2
    have s3 := int_sq_nonneg a3
    have s4 := int_sq_nonneg a4
    have s5 := int_sq_nonneg a5
    have hid : 2 * galoisNorm ⟨a0, a1, a2, a3, a4, a5⟩ =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5) + (a1 - a2) * (a1 - a2) +
        (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) + (a1 - a5) * (a1 - a5) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5) +
        (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) + (a4 - a5) * (a4 - a5) +
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 := by
      unfold galoisNorm mul conj; dsimp only; grind
    omega

theorem galoisNorm_lincomb (a b : Int) (u v : Cyc7) :
    galoisNorm (add (smul a u) (smul b v)) =
      (a * a) * galoisNorm u + (a * b) * tr (mul u (conj v)) + (b * b) * galoisNorm v := by
  cases u; cases v; unfold galoisNorm tr add smul mul conj; dsimp only; grind

theorem tr_mul_conj_sq_le (u v : Cyc7) :
    tr (mul u (conj v)) * tr (mul u (conj v)) <= 4 * galoisNorm u * galoisNorm v := by
  let A := galoisNorm u
  let B := galoisNorm v
  let T := tr (mul u (conj v))
  have hA : 0 <= A := galoisNorm_nonneg u
  have hB : 0 <= B := galoisNorm_nonneg v
  by_cases hB0 : B = 0
  · have hq := galoisNorm_nonneg (add (smul 1 u) (smul (-(A + 1) * T) v))
    rw [galoisNorm_lincomb] at hq
    change 0 <= (1 * 1) * A + (1 * (-(A + 1) * T)) * T + ((-(A + 1) * T) * (-(A + 1) * T)) * B at hq
    rw [hB0, Int.mul_zero, Int.add_zero] at hq
    have hT0 : T = 0 := by
      by_cases hnz : T = 0
      · exact hnz
      · have hsq : 1 <= T * T := by
          match Int.le_total 0 T with
          | Or.inl h =>
            have h1t : 1 <= T := by omega
            have hmul := Int.mul_le_mul h1t h1t (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -T := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-T) * (-T) = T * T := by grind
            omega
        have hm := Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 <= A + 1)
        have hre : 1 * (-(A + 1) * T) * T = -((A + 1) * (T * T)) := by grind
        omega
    change T * T <= 4 * A * B
    rw [hT0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have hq := galoisNorm_nonneg (add (smul (2 * B) u) (smul (-T) v))
    rw [galoisNorm_lincomb] at hq
    change 0 <= ((2 * B) * (2 * B)) * A + ((2 * B) * (-T)) * T + ((-T) * (-T)) * B at hq
    have hid : ((2 * B) * (2 * B)) * A + ((2 * B) * (-T)) * T + ((-T) * (-T)) * B =
               B * (4 * A * B - T * T) := by grind
    rw [hid] at hq
    change T * T <= 4 * A * B
    by_cases hle : T * T <= 4 * A * B
    · exact hle
    · exfalso
      have hneg := Int.mul_neg_of_pos_of_neg hBpos (by omega : 4 * A * B - T * T < 0)
      omega

/-- **2-LINE NUCLEAR TRACE IDENTITY**:
    Whenever `v * conj v = ofInt C`, `galoisNorm (u * v) = C * galoisNorm u` and hence
    `tr ((u * conj u) * v)^2 <= 4 * C * galoisNorm(u)^2`! -/
theorem tr_self_mul_bound (u v : Cyc7) (C : Int) (hv : mul v (conj v) = ofInt C) :
    tr (mul (mul u (conj u)) v) * tr (mul (mul u (conj u)) v) <=
      4 * C * (galoisNorm u * galoisNorm u) := by
  have hgn : galoisNorm (mul u v) = C * galoisNorm u := by
    unfold galoisNorm
    have h1 : mul (mul u v) (conj (mul u v)) = mul (ofInt C) (mul u (conj u)) := by
      calc mul (mul u v) (conj (mul u v))
          = mul (mul u v) (mul (conj u) (conj v)) := by rw [conj_mul]
        _ = mul u (mul v (mul (conj u) (conj v))) := by rw [mul_assoc]
        _ = mul u (mul (mul (conj u) (conj v)) v) := by rw [mul_comm v]
        _ = mul u (mul (conj u) (mul (conj v) v)) := by rw [mul_assoc]
        _ = mul (mul u (conj u)) (mul (conj v) v) := by rw [← mul_assoc]
        _ = mul (mul u (conj u)) (mul v (conj v)) := by rw [mul_comm (conj v) v]
        _ = mul (mul u (conj u)) (ofInt C) := by rw [hv]
        _ = mul (ofInt C) (mul u (conj u)) := by rw [mul_comm]
    rw [h1]
    generalize mul u (conj u) = w
    cases w
    unfold mul ofInt
    dsimp only
    grind
  have hre : mul (mul u (conj u)) v = mul (mul u v) (conj u) := by
    rw [mul_assoc, mul_comm (conj u) v, ← mul_assoc]
  rw [hre]
  have hcs := tr_mul_conj_sq_le (mul u v) u
  rw [hgn] at hcs
  have hre2 : 4 * (C * galoisNorm u) * galoisNorm u = 4 * C * (galoisNorm u * galoisNorm u) := by
    grind
  rw [hre2] at hcs
  exact hcs

def zetaPow (r : Nat) : Cyc7 :=
  match r % 7 with | 0 => one | 1 => z1 | 2 => z2 | 3 => z3 | 4 => z4 | 5 => z5 | _ => z6

theorem zetaPow_mod (r : Nat) : zetaPow (r % 7) = zetaPow r := by
  unfold zetaPow; simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  dsimp only at hf
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 7, conj (zetaPow r.val) = zetaPow (7 - r.val) := by decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (6 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 7, Nat.mod_lt r (by omega)⟩
  dsimp only at h1
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (6 * r), ← zetaPow_mod (7 - r % 7)]
  have hm : (7 - r % 7) % 7 = (6 * r) % 7 := by omega
  rw [hm]

private theorem ofInt_add (a b : Int) : add (ofInt a) (ofInt b) = ofInt (a + b) := by
  simp [add, ofInt]

private theorem ofInt_mul (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  simp [mul, ofInt]

private theorem ofInt_conj (a : Int) : conj (ofInt a) = ofInt a := by
  simp [conj, ofInt]

end Cyc7

/-! ### Part 2: Pure-Int `L^1`-Weighted Sum Bound & Exact Furstenberg-Sárközy on `F_7^n` -/

def indInt (b : Bool) : Int := if b then 1 else 0

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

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
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_right c f k]; grind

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

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

/-- **4-LINE PURE-INT `L^1`-WEIGHTED SUM-OF-SQUARES BOUND (ZERO SQUARE ROOTS!)**:
    If `0 <= K` and `∀ i < m, 0 <= a_i ∧ t_i^2 <= K * a_i^2`, then `(∑ t_i)^2 <= K * (∑ a_i)^2`! -/
theorem int_sum_sq_le_K_sum_abs_sq (t a : Nat → Int) (K : Int) (hK : 0 <= K) :
    ∀ m, (∀ i, i < m → 0 <= a i ∧ t i * t i <= K * (a i * a i)) →
      intFinSum t m * intFinSum t m <= K * (intFinSum a m * intFinSum a m)
  | 0, _ => by simp [intFinSum]
  | m + 1, h => by
    have ih := int_sum_sq_le_K_sum_abs_sq t a K hK m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hm := h m (Nat.lt_succ_self m)
    have hA_nn : 0 <= intFinSum a m := intFinSum_nonneg m (fun i hi => (h i (Nat.lt_succ_of_lt hi)).1)
    let T := intFinSum t m
    let A := intFinSum a m
    change T * T <= K * (A * A) at ih
    have hcross : T * t m <= K * (A * a m) := by
      have hR_nn : 0 <= K * (A * a m) := Int.mul_nonneg hK (Int.mul_nonneg hA_nn hm.1)
      by_cases hneg : T * t m <= 0
      · omega
      · have hsq : (T * t m) * (T * t m) <= (K * (A * a m)) * (K * (A * a m)) := by
          have h1 := Int.mul_le_mul ih hm.2 (Cyc7.int_sq_nonneg _) (Int.mul_nonneg hK (Cyc7.int_sq_nonneg _))
          have hl : (T * T) * (t m * t m) = (T * t m) * (T * t m) := by grind
          have hr : (K * (A * A)) * (K * (a m * a m)) = (K * (A * a m)) * (K * (A * a m)) := by grind
          rw [hl, hr] at h1
          exact h1
        by_cases hgt : K * (A * a m) < T * t m
        · exfalso
          have hlt1 := Int.mul_lt_mul_of_pos_left hgt (by omega : 0 < T * t m)
          have hlt2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hgt) hR_nn
          omega
        · omega
    simp only [intFinSum]
    change (T + t m) * (T + t m) <= K * ((A + a m) * (A + a m))
    have hre : K * ((A + a m) * (A + a m)) - (T + t m) * (T + t m) =
               (K * (A * A) - T * T) + (K * (a m * a m) - t m * t m) + 2 * (K * (A * a m) - T * t m) := by
      grind
    omega

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c7FinSum_zero : ∀ k, c7FinSum (fun _ => Cyc7.zero) k = Cyc7.zero
  | 0 => rfl
  | k + 1 => by simp [c7FinSum, c7FinSum_zero k, Cyc7.add_zero]

theorem c7FinSum_add (f g : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.add (f i) (g i)) k = Cyc7.add (c7FinSum f k) (c7FinSum g k)
  | 0 => by simp [c7FinSum, Cyc7.add_zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_add f g k]
    cases c7FinSum f k; cases c7FinSum g k; cases f k; cases g k
    simp [Cyc7.add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem c7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul c (f i)) k = Cyc7.mul c (c7FinSum f k)
  | 0 => by simp [c7FinSum, Cyc7.mul_zero]
  | k + 1 => by simp only [c7FinSum]; rw [c7FinSum_mul_left c f k, Cyc7.mul_add]

theorem c7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul (f i) c) k = Cyc7.mul (c7FinSum f k) c
  | 0 => by simp [c7FinSum, Cyc7.zero_mul]
  | k + 1 => by simp only [c7FinSum]; rw [c7FinSum_mul_right c f k, Cyc7.add_mul]

theorem c7FinSum_conj (f : Nat → Cyc7) :
    ∀ k, Cyc7.conj (c7FinSum f k) = c7FinSum (fun i => Cyc7.conj (f i)) k
  | 0 => by simp [c7FinSum, Cyc7.conj, Cyc7.zero]
  | k + 1 => by simp only [c7FinSum]; rw [Cyc7.conj_add, c7FinSum_conj f k]

theorem c7FinSum_tr (f : Nat → Cyc7) :
    ∀ k, Cyc7.tr (c7FinSum f k) = intFinSum (fun i => Cyc7.tr (f i)) k
  | 0 => by simp [c7FinSum, intFinSum, Cyc7.tr, Cyc7.zero]
  | k + 1 => by simp only [c7FinSum, intFinSum, Cyc7.tr_add, c7FinSum_tr f k]

theorem c7FinSum_swap (F : Nat → Nat → Cyc7) :
    ∀ m k, c7FinSum (fun i => c7FinSum (fun j => F i j) k) m =
           c7FinSum (fun j => c7FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c7FinSum]
    rw [c7FinSum_zero]
  | m + 1, k => by
    simp only [c7FinSum]
    rw [c7FinSum_swap F m k, c7FinSum_add (fun j => c7FinSum (fun i => F i j) m) (fun j => F m j) k]

theorem c7FinSum_indicator (g : Nat → Cyc7) (x0 : Nat) :
    ∀ M, x0 < M → c7FinSum (fun y => if y = x0 then g y else Cyc7.zero) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [c7FinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : c7FinSum (fun y => if y = M then g y else Cyc7.zero) M = Cyc7.zero := by
        calc c7FinSum (fun y => if y = M then g y else Cyc7.zero) M
            = c7FinSum (fun _ => Cyc7.zero) M := c7FinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = Cyc7.zero := c7FinSum_zero M
      simp [hz, Cyc7.zero_add]
    · simp [heq, c7FinSum_indicator g x0 M (by omega), Cyc7.add_zero]

private theorem c7FinSum_ofInt (F : Nat → Int) :
    ∀ k, c7FinSum (fun i => Cyc7.ofInt (F i)) k = Cyc7.ofInt (intFinSum F k)
  | 0 => rfl
  | k + 1 => by
    simp only [c7FinSum, intFinSum]
    rw [c7FinSum_ofInt F k, Cyc7.ofInt_add]

private theorem c7FinSum_one : ∀ k, c7FinSum (fun _ => Cyc7.one) k = Cyc7.ofInt (k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_one k]
    change Cyc7.add (Cyc7.ofInt (k : Int)) (Cyc7.ofInt 1) = Cyc7.ofInt ((k + 1 : Nat) : Int)
    rw [Cyc7.ofInt_add]
    congr 1

theorem c7FinSum_base7_split (f : Nat → Cyc7) :
    ∀ m, c7FinSum f (7 * m) = c7FinSum (fun r => c7FinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [c7FinSum, Cyc7.add_zero]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [c7FinSum]
    rw [c7FinSum_base7_split f m]
    simp only [c7FinSum, Cyc7.zero_add]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1' : 1 + 7 * m = 7 * m + 1 := by omega
    have h2' : 2 + 7 * m = 7 * m + 2 := by omega
    have h3' : 3 + 7 * m = 7 * m + 3 := by omega
    have h4' : 4 + 7 * m = 7 * m + 4 := by omega
    have h5' : 5 + 7 * m = 7 * m + 5 := by omega
    have h6' : 6 + 7 * m = 7 * m + 6 := by omega
    rw [h0, h1', h2', h3', h4', h5', h6']
    cases c7FinSum (fun q => f (0 + 7 * q)) m
    cases c7FinSum (fun q => f (1 + 7 * q)) m
    cases c7FinSum (fun q => f (2 + 7 * q)) m
    cases c7FinSum (fun q => f (3 + 7 * q)) m
    cases c7FinSum (fun q => f (4 + 7 * q)) m
    cases c7FinSum (fun q => f (5 + 7 * q)) m
    cases c7FinSum (fun q => f (6 + 7 * q)) m
    cases f (7 * m)
    cases f (7 * m + 1)
    cases f (7 * m + 2)
    cases f (7 * m + 3)
    cases f (7 * m + 4)
    cases f (7 * m + 5)
    cases f (7 * m + 6)
    simp [Cyc7.add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def f7Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (7 - x % 7) % 7 + 7 * f7Neg n (x / 7)

def f7Sub (n x y : Nat) : Nat := f7Add n x (f7Neg n y)

def f7Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => ((a % 7) * (x % 7) + f7Dot n (a / 7) (x / 7)) % 7

def sqVec7 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, d => ((d % 7) * (d % 7)) % 7 + 7 * sqVec7 n (d / 7)

def chi7 (n a x : Nat) : Cyc7 := Cyc7.zetaPow (f7Dot n a x)

theorem f7Add_lt : ∀ n x y, f7Add n x y < 7 ^ n
  | 0, _, _ => by simp [f7Add]
  | n + 1, x, y => by
    simp only [f7Add, Nat.pow_succ]
    have ih := f7Add_lt n (x / 7) (y / 7)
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

theorem f7Sub_eq_zero_iff (n a b : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) :
    f7Sub n a b = 0 ↔ a = b := by
  constructor
  · intro h0
    unfold f7Sub at h0
    have h1 : f7Add n (f7Add n a (f7Neg n b)) b = a := by
      rw [f7Add_assoc, f7Add_comm n (f7Neg n b) b, f7Add_neg_self, f7Add_zero_right n a ha]
    rw [h0, f7Add_comm, f7Add_zero_right n b hb] at h1
    exact h1.symm
  · intro heq
    subst heq
    exact f7Add_neg_self n a

theorem f7Dot_comm : ∀ n a x, f7Dot n a x = f7Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_comm n (a / 7) (x / 7), Nat.mul_comm (a % 7) (x % 7)]

private theorem mod7_mul_mod_add_mod (u v w : Nat) :
    (u * (v % 7) + w % 7) % 7 = (u * v + w) % 7 := by
  rw [Nat.add_mod, Nat.mul_mod u (v % 7), Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod7_add_mod_mod (u v : Nat) :
    (u % 7 + v % 7) % 7 = (u + v) % 7 := by
  rw [← Nat.add_mod]

private theorem mod7_mul_mod_right (u v : Nat) :
    (u * (v % 7)) % 7 = (u * v) % 7 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem f7Dot_add_right : ∀ n a x y, f7Dot n a (f7Add n x y) = (f7Dot n a x + f7Dot n a y) % 7
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f7Add, f7Dot]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hm, hd, f7Dot_add_right n (a / 7) (x / 7) (y / 7)]
    rw [mod7_mul_mod_add_mod, mod7_add_mod_mod]
    congr 1
    grind

theorem f7Dot_neg_right : ∀ n a x, f7Dot n a (f7Neg n x) = (6 * f7Dot n a x) % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Neg, f7Dot]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Dot_neg_right n (a / 7) (x / 7)]
    have h6 : (7 - x % 7) % 7 = (6 * (x % 7)) % 7 := by omega
    rw [h6, mod7_mul_mod_add_mod, mod7_mul_mod_right]
    congr 1
    grind

private theorem f7Dot_zero_left : ∀ k x, f7Dot k 0 x = 0
  | 0, _ => rfl
  | k + 1, x => by simp [f7Dot, f7Dot_zero_left k]

theorem chi7_comm (n a x : Nat) : chi7 n a x = chi7 n x a := by
  unfold chi7; rw [f7Dot_comm]

theorem chi7_add_right (n a x y : Nat) :
    chi7 n a (f7Add n x y) = Cyc7.mul (chi7 n a x) (chi7 n a y) := by
  unfold chi7; rw [f7Dot_add_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]

theorem chi7_conj (n a x : Nat) : Cyc7.conj (chi7 n a x) = chi7 n a (f7Neg n x) := by
  unfold chi7; rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]

theorem chi7_sub_right (n a x y : Nat) :
    chi7 n a (f7Sub n x y) = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n a y)) := by
  rw [f7Sub, chi7_add_right, chi7_conj]

theorem chi7_sum_single_1d :
    ∀ d : Fin 7, c7FinSum (fun r => Cyc7.zetaPow (d.val * r)) 7 =
      if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

theorem chi7_sum_single :
    ∀ n c, c < 7 ^ n →
      c7FinSum (fun x => chi7 n c x) (7 ^ n) =
        if c = 0 then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero
  | 0, c, hc => by
    have h0 : c = 0 := by simp at hc; omega
    subst h0
    simp [c7FinSum, chi7, f7Dot, Cyc7.zetaPow, Cyc7.ofInt, Cyc7.zero_add, Cyc7.one]
  | n + 1, c, hc => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, c7FinSum_base7_split]
    have hsplit : ∀ r, r < 7 →
        c7FinSum (fun q => chi7 (n + 1) c (r + 7 * q)) (7 ^ n) =
        Cyc7.mul (Cyc7.zetaPow ((c % 7) * r)) (c7FinSum (fun q => chi7 n (c / 7) q) (7 ^ n)) := by
      intro r hr
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n)
      intro q _
      unfold chi7
      simp only [f7Dot]
      have hm : (r + 7 * q) % 7 = r := by omega
      have hd : (r + 7 * q) / 7 = q := by omega
      rw [hm, hd, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]
    rw [c7FinSum_congr 7 hsplit, c7FinSum_mul_right,
        chi7_sum_single n (c / 7) (by rw [Nat.pow_succ] at hc; omega)]
    have h1d := chi7_sum_single_1d ⟨c % 7, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 7 = 0
    · by_cases hcd : c / 7 = 0
      · have hc0 : c = 0 := by omega
        simp only [hc0, ite_true]
        rw [Cyc7.ofInt_mul]
        congr 1
        rw [Int.pow_succ]
        grind
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

def setCard7 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (7 ^ n)

def T_sq7 (n : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun x => intFinSum (fun d => indInt (A x) * indInt (A (f7Add n x (sqVec7 n d)))) (7 ^ n)) (7 ^ n)

def hatA7 (n : Nat) (A : Nat → Bool) (gam : Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (indInt (A x))) (chi7 n gam x)) (7 ^ n)

def hatMuSq7 (n : Nat) (gam : Nat) : Cyc7 :=
  c7FinSum (fun d => chi7 n gam (sqVec7 n d)) (7 ^ n)

theorem gauss1_sq_norm_fin :
    ∀ a : Fin 7, let g := c7FinSum (fun r => Cyc7.zetaPow (a.val * r * r)) 7
      Cyc7.mul g (Cyc7.conj g) = if a.val = 0 then Cyc7.ofInt 49 else Cyc7.ofInt 7 := by
  decide

private theorem int_pow7_pos : ∀ k : Nat, (0 : Int) < (7 : Int) ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := int_pow7_pos k
    rw [Int.pow_succ]
    omega

private theorem nat_pow7_cast (k : Nat) : ((7 ^ k : Nat) : Int) = (7 ^ k : Int) := by
  induction k with
  | zero => rfl
  | succ q ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

theorem hatMuSq7_prod_norm :
    ∀ n gam, gam < 7 ^ n →
      ∃ c : Int, 0 <= c ∧ (gam ≠ 0 → 7 * c <= (7 ^ (2 * n) : Int)) ∧
        Cyc7.mul (hatMuSq7 n gam) (Cyc7.conj (hatMuSq7 n gam)) = Cyc7.ofInt c
  | 0, gam, hgam => by
    have h0 : gam = 0 := by simp at hgam; omega
    subst h0
    refine ⟨1, by omega, fun h => absurd rfl h, ?_⟩
    simp [hatMuSq7, c7FinSum, chi7, f7Dot, Cyc7.zetaPow, Cyc7.zero_add, Cyc7.mul, Cyc7.conj, Cyc7.one, Cyc7.ofInt]
  | n + 1, gam, hgam => by
    match hatMuSq7_prod_norm n (gam / 7) (by rw [Nat.pow_succ] at hgam; omega) with
    | ⟨c, hc_nn, hc_nz, hih⟩ =>
      have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
      have hfac : hatMuSq7 (n + 1) gam =
                  Cyc7.mul (c7FinSum (fun r => Cyc7.zetaPow ((gam % 7) * r * r)) 7) (hatMuSq7 n (gam / 7)) := by
        unfold hatMuSq7
        rw [h7, c7FinSum_base7_split]
        have hsp : ∀ r, r < 7 →
            c7FinSum (fun q => chi7 (n + 1) gam (sqVec7 (n + 1) (r + 7 * q))) (7 ^ n) =
            Cyc7.mul (Cyc7.zetaPow ((gam % 7) * r * r)) (c7FinSum (fun q => chi7 n (gam / 7) (sqVec7 n q)) (7 ^ n)) := by
          intro r hr
          rw [← c7FinSum_mul_left]
          apply c7FinSum_congr (7 ^ n)
          intro q _
          unfold chi7
          simp only [sqVec7, f7Dot]
          have hm : (r + 7 * q) % 7 = r := by omega
          have hd : (r + 7 * q) / 7 = q := by omega
          have hm2 : ((r * r) % 7 + 7 * sqVec7 n q) % 7 = (r * r) % 7 := by omega
          have hd2 : ((r * r) % 7 + 7 * sqVec7 n q) / 7 = sqVec7 n q := by omega
          rw [hm, hd, hm2, hd2, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]
          congr 1
          rw [← Cyc7.zetaPow_mod ((gam % 7) * ((r * r) % 7)), ← Cyc7.zetaPow_mod ((gam % 7) * r * r)]
          congr 1
          rw [mod7_mul_mod_right]
          congr 1
          grind
        rw [c7FinSum_congr 7 hsp, c7FinSum_mul_right]
      rw [hfac, Cyc7.conj_mul]
      have h4m : ∀ x1 y1 x2 y2 : Cyc7,
          Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2) = Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by
        intro x1 y1 x2 y2
        calc Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2)
            = Cyc7.mul x1 (Cyc7.mul y1 (Cyc7.mul x2 y2)) := by rw [Cyc7.mul_assoc]
          _ = Cyc7.mul x1 (Cyc7.mul (Cyc7.mul x2 y2) y1) := by rw [Cyc7.mul_comm y1]
          _ = Cyc7.mul x1 (Cyc7.mul x2 (Cyc7.mul y2 y1)) := by rw [Cyc7.mul_assoc]
          _ = Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y2 y1) := by rw [← Cyc7.mul_assoc]
          _ = Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by rw [Cyc7.mul_comm y2 y1]
      rw [h4m, hih]
      have h1d := gauss1_sq_norm_fin ⟨gam % 7, Nat.mod_lt gam (by omega)⟩
      dsimp only at h1d
      rw [h1d]
      have hpow_step : (49 : Int) * (7 ^ (2 * n) : Int) = (7 ^ (2 * (n + 1)) : Int) := by
        have he : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [he, Int.pow_add]
        grind
      have hc_le_all : c <= (7 ^ (2 * n) : Int) := by
        by_cases h0 : gam / 7 = 0
        · have hz0 : hatMuSq7 n 0 = Cyc7.ofInt (7 ^ n : Int) := by
            unfold hatMuSq7
            have h1 : c7FinSum (fun d => chi7 n 0 (sqVec7 n d)) (7 ^ n) =
                      c7FinSum (fun _ => Cyc7.one) (7 ^ n) :=
              c7FinSum_congr (7 ^ n) (fun d _ => by unfold chi7; rw [f7Dot_zero_left]; rfl)
            rw [h1, c7FinSum_one, nat_pow7_cast]
          rw [h0, hz0] at hih
          have hp : Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.conj (Cyc7.ofInt (7 ^ n : Int))) =
                    Cyc7.ofInt (7 ^ (2 * n) : Int) := by
            rw [Cyc7.ofInt_conj, Cyc7.ofInt_mul]
            congr 1
            rw [← Int.pow_add]
            congr 1
            omega
          rw [hp] at hih
          injection hih with hceq
          omega
        · have hnz := hc_nz h0
          omega
      by_cases hgm : gam % 7 = 0
      · simp only [hgm, ite_true]
        refine ⟨49 * c, by omega, ?_, by rw [Cyc7.ofInt_mul]⟩
        intro hnz
        have hgd : gam / 7 ≠ 0 := by omega
        have h7c := hc_nz hgd
        omega
      · simp only [hgm, ite_false]
        refine ⟨7 * c, by omega, ?_, by rw [Cyc7.ofInt_mul]⟩
        intro _
        omega

private theorem cyc7_mul4_rearr (a b c e : Cyc7) :
    Cyc7.mul (Cyc7.mul a b) (Cyc7.mul c e) = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b e) := by
  calc Cyc7.mul (Cyc7.mul a b) (Cyc7.mul c e)
      = Cyc7.mul a (Cyc7.mul b (Cyc7.mul c e)) := by rw [Cyc7.mul_assoc]
    _ = Cyc7.mul a (Cyc7.mul (Cyc7.mul c e) b) := by rw [Cyc7.mul_comm b]
    _ = Cyc7.mul a (Cyc7.mul c (Cyc7.mul e b)) := by rw [Cyc7.mul_assoc]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul e b) := by rw [← Cyc7.mul_assoc]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b e) := by rw [Cyc7.mul_comm e b]

private theorem cyc7_mul5_rearr (a b c e f : Cyc7) :
    Cyc7.mul (Cyc7.mul (Cyc7.mul a b) (Cyc7.mul c e)) f =
      Cyc7.mul (Cyc7.mul a c) (Cyc7.mul (Cyc7.mul b f) e) := by
  calc Cyc7.mul (Cyc7.mul (Cyc7.mul a b) (Cyc7.mul c e)) f
      = Cyc7.mul (Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b e)) f := by rw [cyc7_mul4_rearr]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul (Cyc7.mul b e) f) := by rw [Cyc7.mul_assoc]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b (Cyc7.mul e f)) := by rw [Cyc7.mul_assoc b e f]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b (Cyc7.mul f e)) := by rw [Cyc7.mul_comm e f]
    _ = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul (Cyc7.mul b f) e) := by rw [← Cyc7.mul_assoc b f e]

/-- **MAIN S3 THEOREM 1 (EXACT SHARP CONSTANT-7 FURSTENBERG-SÁRKÖZY THEOREM ON `F_7^n` OVER `Z[ζ_7]`)**:
    For EVERY `n : Nat` and EVERY `A ⊆ F_7^n`:
      `7 * (T_sq7 n A - |A|^2)^2 <= |A|^2 * (7^n - |A|)^2`! -/
theorem s3_furstenberg_sarkozy_f7_exact (n : Nat) (A : Nat → Bool) :
    7 * ((T_sq7 n A - setCard7 n A * setCard7 n A) * (T_sq7 n A - setCard7 n A * setCard7 n A)) <=
      (setCard7 n A * setCard7 n A) * (((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A)) := by
  let M := 7 ^ n
  -- Step 1: Exact Plancherel identity `∑_{gam < M} |hatA(gam)|^2 * hatMuSq(gam) = ofInt (7^n * T_sq(A))`
  have hpl : c7FinSum (fun gam => Cyc7.mul (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))) (hatMuSq7 n gam)) M =
             Cyc7.ofInt ((7 ^ n : Int) * T_sq7 n A) := by
    have hexp : ∀ gam, gam < M →
        Cyc7.mul (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))) (hatMuSq7 n gam) =
        c7FinSum (fun x => c7FinSum (fun d => c7FinSum (fun y =>
          Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n (f7Add n x (sqVec7 n d)) y))) M) M) M := by
      intro gam _
      unfold hatA7 hatMuSq7
      rw [c7FinSum_conj, ← c7FinSum_mul_right, ← c7FinSum_mul_right]
      apply c7FinSum_congr M
      intro x _
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr M
      intro d _
      rw [← c7FinSum_mul_left, ← c7FinSum_mul_right]
      apply c7FinSum_congr M
      intro y _
      rw [Cyc7.conj_mul, chi7_sub_right, chi7_add_right, Cyc7.ofInt_conj, ← Cyc7.ofInt_mul]
      exact cyc7_mul5_rearr _ _ _ _ _
    rw [c7FinSum_congr M hexp, c7FinSum_swap]
    have hsw1 : ∀ x, x < M →
        c7FinSum (fun gam => c7FinSum (fun d => c7FinSum (fun y =>
          Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n (f7Add n x (sqVec7 n d)) y))) M) M) M =
        c7FinSum (fun d => c7FinSum (fun y => c7FinSum (fun gam =>
          Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n (f7Add n x (sqVec7 n d)) y))) M) M) M := by
      intro x _
      rw [c7FinSum_swap]
      apply c7FinSum_congr M
      intro d _
      rw [c7FinSum_swap]
    rw [c7FinSum_congr M hsw1]
    have hdiag : ∀ x d, x < M → d < M →
        c7FinSum (fun y => c7FinSum (fun gam =>
          Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n (f7Add n x (sqVec7 n d)) y))) M) M =
        Cyc7.ofInt ((7 ^ n : Int) * (indInt (A x) * indInt (A (f7Add n x (sqVec7 n d))))) := by
      intro x d _ _
      let y0 := f7Add n x (sqVec7 n d)
      have hy0 : y0 < M := f7Add_lt n _ _
      have hy_e : ∀ y, y < M →
          c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n y0 y))) M =
          if y = y0 then Cyc7.ofInt ((7 ^ n : Int) * (indInt (A x) * indInt (A y0))) else Cyc7.zero := by
        intro y hy
        rw [c7FinSum_mul_left]
        rw [c7FinSum_congr M (fun gam _ => chi7_comm n gam _), chi7_sum_single n (f7Sub n y0 y) (f7Add_lt n _ _)]
        by_cases heq : y = y0
        · subst heq
          simp only [f7Sub, f7Add_neg_self, ite_true]
          rw [Cyc7.ofInt_mul]
          congr 1
          grind
        · have hnz : f7Sub n y0 y ≠ 0 := fun h0 => heq ((f7Sub_eq_zero_iff n y0 y hy0 hy).mp h0).symm
          simp [heq, hnz, Cyc7.mul_zero]
      rw [c7FinSum_congr M hy_e,
          c7FinSum_indicator (fun _ => Cyc7.ofInt ((7 ^ n : Int) * (indInt (A x) * indInt (A y0)))) y0 M hy0]
    rw [c7FinSum_congr M (fun x hx => c7FinSum_congr M (fun d hd => hdiag x d hx hd))]
    have h2d : c7FinSum (fun x => c7FinSum (fun d =>
                 Cyc7.ofInt ((7 ^ n : Int) * (indInt (A x) * indInt (A (f7Add n x (sqVec7 n d)))))) M) M =
               Cyc7.ofInt (intFinSum (fun x => intFinSum (fun d =>
                 (7 ^ n : Int) * (indInt (A x) * indInt (A (f7Add n x (sqVec7 n d))))) M) M) := by
      rw [← c7FinSum_ofInt]
      apply c7FinSum_congr M
      intro x _
      exact c7FinSum_ofInt _ M
    rw [h2d]
    congr 1
    unfold T_sq7
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro x _
    rw [← intFinSum_mul_left]
  -- Step 2: Exact Parseval `∑_{gam < M} galoisNorm(hatA(gam)) = 3 * 7^n * |A|`
  have hpars : intFinSum (fun gam => Cyc7.galoisNorm (hatA7 n A gam)) M = 3 * (7 ^ n : Int) * setCard7 n A := by
    have hpl2 : c7FinSum (fun gam => Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))) M =
                Cyc7.ofInt ((7 ^ n : Int) * setCard7 n A) := by
      have hexp : ∀ gam, gam < M →
          Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam)) =
          c7FinSum (fun x => c7FinSum (fun y =>
            Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n x y))) M) M := by
        intro gam _
        unfold hatA7
        rw [c7FinSum_conj, ← c7FinSum_mul_right]
        apply c7FinSum_congr M
        intro x _
        rw [← c7FinSum_mul_left]
        apply c7FinSum_congr M
        intro y _
        rw [Cyc7.conj_mul, chi7_sub_right, Cyc7.ofInt_conj, ← Cyc7.ofInt_mul]
        exact cyc7_mul4_rearr _ _ _ _
      rw [c7FinSum_congr M hexp, c7FinSum_swap]
      rw [c7FinSum_congr M (fun x _ => c7FinSum_swap _ M M)]
      have hdiag : ∀ x, x < M →
          c7FinSum (fun y => c7FinSum (fun gam =>
            Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n x y))) M) M =
          Cyc7.ofInt ((7 ^ n : Int) * indInt (A x)) := by
        intro x hx
        have hy_e : ∀ y, y < M →
            c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (indInt (A x) * indInt (A y))) (chi7 n gam (f7Sub n x y))) M =
            if y = x then Cyc7.ofInt ((7 ^ n : Int) * indInt (A x)) else Cyc7.zero := by
          intro y hy
          rw [c7FinSum_mul_left, c7FinSum_congr M (fun gam _ => chi7_comm n gam _),
              chi7_sum_single n (f7Sub n x y) (f7Add_lt n _ _)]
          by_cases heq : y = x
          · subst heq
            simp only [f7Sub, f7Add_neg_self, ite_true]
            rw [Cyc7.ofInt_mul]
            congr 1
            cases A y <;> simp [indInt]
          · have hnz : f7Sub n x y ≠ 0 := fun h0 => heq ((f7Sub_eq_zero_iff n x y hx hy).mp h0).symm
            simp [heq, hnz, Cyc7.mul_zero]
        rw [c7FinSum_congr M hy_e,
            c7FinSum_indicator (fun _ => Cyc7.ofInt ((7 ^ n : Int) * indInt (A x))) x M hx]
      rw [c7FinSum_congr M hdiag, c7FinSum_ofInt, intFinSum_mul_left]
      rfl
    have htr := congrArg Cyc7.tr hpl2
    rw [c7FinSum_tr] at htr
    have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam)))) M =
              2 * intFinSum (fun gam => Cyc7.galoisNorm (hatA7 n A gam)) M := by
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro gam _
      exact Cyc7.tr_mul_conj_eq_2gnorm _
    rw [hl] at htr
    simp only [Cyc7.ofInt, Cyc7.tr] at htr
    have htr' : 6 * ((7 ^ n : Int) * setCard7 n A) - 0 - 0 - 0 - 0 - 0 = 2 * (3 * (7 ^ n : Int) * setCard7 n A) := by
      grind
    rw [htr'] at htr
    omega
  -- Step 3: Peel off `gam = 0`, apply `tr_self_mul_bound` + `int_sum_sq_le_K_sum_abs_sq`
  have hhat0 : hatA7 n A 0 = Cyc7.ofInt (setCard7 n A) := by
    unfold hatA7 setCard7
    have h1 : c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (indInt (A x))) (chi7 n 0 x)) M =
              c7FinSum (fun x => Cyc7.ofInt (indInt (A x))) M :=
      c7FinSum_congr M (fun x _ => by
        unfold chi7
        rw [f7Dot_zero_left]
        exact Cyc7.mul_one _)
    rw [h1]
    exact c7FinSum_ofInt (fun x => indInt (A x)) M
  have hmu0 : hatMuSq7 n 0 = Cyc7.ofInt (7 ^ n : Int) := by
    unfold hatMuSq7
    have h1 : c7FinSum (fun d => chi7 n 0 (sqVec7 n d)) M = c7FinSum (fun _ => Cyc7.one) M :=
      c7FinSum_congr M (fun d _ => by unfold chi7; rw [f7Dot_zero_left]; rfl)
    rw [h1, c7FinSum_one]
    change Cyc7.ofInt ((7 ^ n : Nat) : Int) = Cyc7.ofInt (7 ^ n : Int)
    rw [nat_pow7_cast]
  let t : Nat → Int := fun gam =>
    Cyc7.tr (Cyc7.mul (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))) (hatMuSq7 n gam))
  let a : Nat → Int := fun gam => Cyc7.galoisNorm (hatA7 n A gam)
  have ht0 : t 0 = 6 * (7 ^ n : Int) * (setCard7 n A * setCard7 n A) := by
    unfold t
    rw [hhat0, hmu0, Cyc7.ofInt_conj, Cyc7.ofInt_mul, Cyc7.ofInt_mul]
    simp [Cyc7.ofInt, Cyc7.tr]
    grind
  have ha0 : a 0 = 3 * (setCard7 n A * setCard7 n A) := by
    unfold a
    rw [hhat0, Cyc7.galoisNorm_ofInt]
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hsplit : ∀ (f : Nat → Int) k, intFinSum f (k + 1) = f 0 + intFinSum (fun j => f (j + 1)) k := by
    intro f k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih =>
      change intFinSum f (q + 1) + f (q + 1) = f 0 + (intFinSum (fun j => f (j + 1)) q + f (q + 1))
      rw [ih]
      omega
  have htr_pl := congrArg Cyc7.tr hpl
  rw [c7FinSum_tr] at htr_pl
  simp only [Cyc7.ofInt, Cyc7.tr] at htr_pl
  have hM_succ : M = (M - 1) + 1 := by omega
  have hrem_t : 6 * (7 ^ n : Int) * (T_sq7 n A - setCard7 n A * setCard7 n A) =
                intFinSum (fun j => t (j + 1)) (M - 1) := by
    change intFinSum t M = 6 * ((7 ^ n : Int) * T_sq7 n A) - 0 - 0 - 0 - 0 - 0 at htr_pl
    rw [hM_succ, hsplit t (M - 1), ht0] at htr_pl
    grind
  have hrem_a : intFinSum (fun j => a (j + 1)) (M - 1) =
                3 * setCard7 n A * ((7 ^ n : Int) - setCard7 n A) := by
    change intFinSum a M = 3 * (7 ^ n : Int) * setCard7 n A at hpars
    rw [hM_succ, hsplit a (M - 1), ha0] at hpars
    grind
  have hpt7 : ∀ j, j < M - 1 →
      0 <= a (j + 1) ∧
      (7 * t (j + 1)) * (7 * t (j + 1)) <= (28 * (7 ^ (2 * n) : Int)) * (a (j + 1) * a (j + 1)) := by
    intro j hj
    refine ⟨Cyc7.galoisNorm_nonneg _, ?_⟩
    have hj_lt : j + 1 < 7 ^ n := by unfold M at hj; omega
    match hatMuSq7_prod_norm n (j + 1) hj_lt with
    | ⟨c, _, hc_nz, hprod⟩ =>
      have htr_b := Cyc7.tr_self_mul_bound (hatA7 n A (j + 1)) (hatMuSq7 n (j + 1)) c hprod
      have h7c : 7 * c <= (7 ^ (2 * n) : Int) := hc_nz (by omega)
      have hm := Int.mul_le_mul_of_nonneg_left htr_b (by omega : (0 : Int) <= 49)
      have hm2 := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left h7c (by omega : (0 : Int) <= 28))
        (Cyc7.int_sq_nonneg (a (j + 1)))
      have hl : 49 * (t (j + 1) * t (j + 1)) = (7 * t (j + 1)) * (7 * t (j + 1)) := by grind
      have hr : 49 * (4 * c * (a (j + 1) * a (j + 1))) = 28 * (7 * c) * (a (j + 1) * a (j + 1)) := by grind
      rw [hl, hr] at hm
      exact Int.le_trans hm hm2
  have hpow2_pos : (0 : Int) < (7 ^ (2 * n) : Int) := int_pow7_pos (2 * n)
  have hK_nn : (0 : Int) <= 28 * (7 ^ (2 * n) : Int) := by omega
  have hsum7 := int_sum_sq_le_K_sum_abs_sq
    (fun j => 7 * t (j + 1)) (fun j => a (j + 1)) (28 * (7 ^ (2 * n) : Int)) hK_nn (M - 1) hpt7
  rw [intFinSum_mul_left, ← hrem_t, hrem_a] at hsum7
  have hpow2 : (7 ^ n : Int) * (7 ^ n : Int) = (7 ^ (2 * n) : Int) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hl_eq : (7 * (6 * (7 ^ n : Int) * (T_sq7 n A - setCard7 n A * setCard7 n A))) *
               (7 * (6 * (7 ^ n : Int) * (T_sq7 n A - setCard7 n A * setCard7 n A))) =
               (252 * (7 ^ (2 * n) : Int)) *
                 (7 * ((T_sq7 n A - setCard7 n A * setCard7 n A) * (T_sq7 n A - setCard7 n A * setCard7 n A))) := by
    rw [← hpow2]
    grind
  have hr_eq : (28 * (7 ^ (2 * n) : Int)) *
               ((3 * setCard7 n A * ((7 ^ n : Int) - setCard7 n A)) *
                (3 * setCard7 n A * ((7 ^ n : Int) - setCard7 n A))) =
               (252 * (7 ^ (2 * n) : Int)) *
                 ((setCard7 n A * setCard7 n A) * (((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A))) := by
    grind
  rw [hl_eq, hr_eq] at hsum7
  have hpos : (0 : Int) < 252 * (7 ^ (2 * n) : Int) := by omega
  by_cases hle : 7 * ((T_sq7 n A - setCard7 n A * setCard7 n A) * (T_sq7 n A - setCard7 n A * setCard7 n A)) <=
                 (setCard7 n A * setCard7 n A) * (((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A))
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left (by omega :
      (setCard7 n A * setCard7 n A) * (((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A)) <
      7 * ((T_sq7 n A - setCard7 n A * setCard7 n A) * (T_sq7 n A - setCard7 n A * setCard7 n A))) hpos
    omega

/-- **COROLLARY (SQUARE-DIFFERENCE-FREE BOUND ON `F_7^n`)**:
    If `A ⊆ F_7^n` (`|A| > 0`) contains NO nonzero coordinatewise square-difference (`T_sq7 n A = |A|`),
    then `7 * (|A| - 1)^2 <= (7^n - |A|)^2` (and at `n = 1`, this forces `|A| <= 2`). -/
theorem s3_furstenberg_sarkozy_f7_free_bound (n : Nat) (A : Nat → Bool)
    (hpos : 0 < setCard7 n A) (hfree : T_sq7 n A = setCard7 n A) :
    7 * ((setCard7 n A - 1) * (setCard7 n A - 1)) <=
      ((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A) := by
  have h := s3_furstenberg_sarkozy_f7_exact n A
  rw [hfree] at h
  have hre : 7 * ((setCard7 n A - setCard7 n A * setCard7 n A) * (setCard7 n A - setCard7 n A * setCard7 n A)) =
             (setCard7 n A * setCard7 n A) * (7 * ((setCard7 n A - 1) * (setCard7 n A - 1))) := by
    grind
  rw [hre] at h
  have ha2 : 0 < setCard7 n A * setCard7 n A := Int.mul_pos hpos hpos
  by_cases hle : 7 * ((setCard7 n A - 1) * (setCard7 n A - 1)) <=
                 ((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left (by omega :
      ((7 ^ n : Int) - setCard7 n A) * ((7 ^ n : Int) - setCard7 n A) <
      7 * ((setCard7 n A - 1) * (setCard7 n A - 1))) ha2
    omega

/-- Nonvacuity witness for `s3_furstenberg_sarkozy_f7_free_bound`:
    in `F_7^2`, the 2-element set `{(0, 0), (3, 1)}` (encoded as `{0, 10}`) has
    cardinality `2 > 0` and no nonzero coordinatewise square-difference (`T_sq7 2 A = 2`). -/
theorem nonvacuity_s3_furstenberg_sarkozy_f7_free_bound :
    ∃ A : Nat → Bool, setCard7 2 A = 2 ∧ 0 < setCard7 2 A ∧ T_sq7 2 A = setCard7 2 A := by
  let A : Nat → Bool := fun x => x == 0 || x == 10
  have hcard : setCard7 2 A = 2 := by decide
  have hT : T_sq7 2 A = 2 := by
    unfold T_sq7
    let g : Nat → Int := fun x =>
      intFinSum (fun d => indInt (A x) * indInt (A (f7Add 2 x (sqVec7 2 d)))) 49
    have hg0 : g 0 = 1 := by decide
    have hg10 : g 10 = 1 := by decide
    have hsplit_eq : intFinSum g 49 =
        intFinSum (fun x => (if x = 0 then (1 : Int) else 0) + (if x = 10 then (1 : Int) else 0)) 49 := by
      apply intFinSum_congr 49
      intro x _
      by_cases hx0 : x = 0
      · subst hx0; simp [hg0]
      · by_cases hx10 : x = 10
        · subst hx10; simp [hg10]
        · have hA0 : indInt (A x) = 0 := by simp [A, indInt, hx0, hx10]
          have hgz : g x = 0 := by
            change intFinSum (fun d => indInt (A x) * indInt (A (f7Add 2 x (sqVec7 2 d)))) 49 = 0
            rw [intFinSum_mul_left, hA0]
            simp
          simp [hgz, hx0, hx10]
    change intFinSum g 49 = 2
    rw [hsplit_eq, intFinSum_add]
    decide
  exact ⟨A, hcard, by omega, by omega⟩

/-! ### Part 3: Peluse-Prendiville 2-Step PET / Van der Corput Decoupling for `(x, x+d, x+d^2)` on `Z/MZ` -/

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    unfold r
    calc (x + t) % N
        = (x % N + t % N) % N := Nat.add_mod x t N
      _ = (x % N + (t % N) % N) % N := by rw [Nat.mod_mod]
      _ = (x + t % N) % N := (Nat.add_mod x (t % N) N).symm
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  conv => lhs; arg 2; rw [hsplit]
  rw [intFinSum_split]
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [h1, h2, Int.add_comm]
  conv => rhs; arg 2; rw [(by omega : N = r + a)]
  rw [intFinSum_split]

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => Cyc7.int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => Cyc7.int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => Cyc7.int_sq_nonneg (t * a i + s * b i))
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
    change S * S <= A * B
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => Cyc7.int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => Cyc7.int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => Cyc7.int_sq_nonneg (t * a i j + s * b i j)))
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
    change S * S <= A * B
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

def zSub (M a b : Nat) : Nat := (a + (M - b % M)) % M

def L2_Z (M : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) M

def T_poly3 (M : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d => f0 x * f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) M

/-- **MAIN S3 THEOREM 2 (EXACT PELUSE-PRENDIVILLE 2-STEP PET / VAN DER CORPUT DECOUPLING ON `Z/MZ`)**:
    Eliminates `f0` and `f1` completely from `T_poly3(f0, f1, f2) = ∑_{x, d} f0(x) f1(x+d) f2(x+d^2)`
    via Van der Corput differencing `d_2 = d + h` and shift `v = x + d`! -/
theorem s3_peluse_poly3_pet_decoupling (M : Nat) (hM : 0 < M) (f0 f1 f2 : Nat → Int) :
    (T_poly3 M f0 f1 f2) ^ 4 <=
      (L2_Z M f0 * L2_Z M f0) * (L2_Z M f1 * L2_Z M f1) *
      intFinSum (fun v => intFinSum (fun h =>
        let K := intFinSum (fun d => f2 (zSub M (v + d * d) d) * f2 (zSub M (v + (d + h) * (d + h)) d)) M
        K * K) M) M := by
  dsimp only
  let K : Nat → Nat → Int := fun v h =>
    intFinSum (fun d => f2 (zSub M (v + d * d) d) * f2 (zSub M (v + (d + h) * (d + h)) d)) M
  let S1 : Int := intFinSum (fun v => intFinSum (fun h => (f1 v * f1 ((v + h) % M)) * K v h) M) M
  -- Step 1: CS over `x < M` eliminating `f0`, then Van der Corput shift `d2 = d + h` and `v = x + d`
  have hstep1 : T_poly3 M f0 f1 f2 * T_poly3 M f0 f1 f2 <= L2_Z M f0 * S1 := by
    have hcs := int_cs_1d f0 (fun x => intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) M
    have hT : T_poly3 M f0 f1 f2 =
              intFinSum (fun x => f0 x * intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) M := by
      unfold T_poly3
      apply intFinSum_congr M
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr M
      intro d _
      grind
    rw [← hT] at hcs
    have hS1_eq : intFinSum (fun x => (intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) *
                                      (intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M)) M = S1 := by
      have hexp : ∀ x, x < M →
          (intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) *
          (intFinSum (fun d => f1 ((x + d) % M) * f2 ((x + d * d) % M)) M) =
          intFinSum (fun d => intFinSum (fun h =>
            (f1 ((x + d) % M) * f1 (((x + d) % M + h) % M)) *
            (f2 ((x + d * d) % M) * f2 ((x + (d + h) * (d + h)) % M))) M) M := by
        intro x _
        rw [← intFinSum_mul_right]
        apply intFinSum_congr M
        intro d _
        rw [← intFinSum_mul_left]
        rw [← intFinSum_mod_add_eq M hM
          (fun d2 => (f1 ((x + d) % M) * f2 ((x + d * d) % M)) * (f1 ((x + d2) % M) * f2 ((x + d2 * d2) % M))) d]
        apply intFinSum_congr M
        intro h _
        have e1 : (x + (h + d) % M) % M = ((x + d) % M + h) % M := by
          rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x + d) % M), Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        have e2 : (x + ((h + d) % M) * ((h + d) % M)) % M = (x + (d + h) * (d + h)) % M := by
          have hm : (((h + d) % M) * ((h + d) % M)) % M = ((d + h) * (d + h)) % M := by
            rw [← Nat.mul_mod, Nat.add_comm h d]
          rw [Nat.add_mod x, hm, ← Nat.add_mod]
        rw [e1, e2]
        grind
      rw [intFinSum_congr M hexp, intFinSum_swap]
      have hsh : ∀ d, d < M →
          intFinSum (fun x => intFinSum (fun h =>
            (f1 ((x + d) % M) * f1 (((x + d) % M + h) % M)) *
            (f2 ((x + d * d) % M) * f2 ((x + (d + h) * (d + h)) % M))) M) M =
          intFinSum (fun v => intFinSum (fun h =>
            (f1 v * f1 ((v + h) % M)) *
            (f2 (zSub M (v + d * d) d) * f2 (zSub M (v + (d + h) * (d + h)) d))) M) M := by
        intro d _
        rw [← intFinSum_mod_add_eq M hM (fun v => intFinSum (fun h =>
          (f1 v * f1 ((v + h) % M)) * (f2 (zSub M (v + d * d) d) * f2 (zSub M (v + (d + h) * (d + h)) d))) M) d]
        apply intFinSum_congr M
        intro x _
        apply intFinSum_congr M
        intro h _
        have hcan : ∀ c, zSub M ((x + d) % M + c) d = (x + c) % M := by
          intro c
          unfold zSub
          have hd_lt : d % M < M := Nat.mod_lt d hM
          have hm1 : ((x + d) % M + c) % M = (x + d + c) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod _ (M - d % M), hm1, ← Nat.add_mod]
          have hdm := Nat.div_add_mod d M
          have he : x + d + c + (M - d % M) = (x + c) + (d / M + 1) * M := by grind
          rw [he, Nat.add_mul_mod_self_right]
        rw [hcan (d * d), hcan ((d + h) * (d + h))]
      rw [intFinSum_congr M hsh, intFinSum_swap]
      unfold S1
      apply intFinSum_congr M
      intro v _
      rw [intFinSum_swap]
      apply intFinSum_congr M
      intro h _
      unfold K
      rw [intFinSum_mul_left]
    rw [hS1_eq] at hcs
    exact hcs
  -- Step 2: 2D CS over `(v, h)` eliminating `f1(v) * f1(v + h)`
  have hstep2 : S1 * S1 <= (L2_Z M f1 * L2_Z M f1) * intFinSum (fun v => intFinSum (fun h => K v h * K v h) M) M := by
    have hcs := int_cs_2d (fun v h => f1 v * f1 ((v + h) % M)) K M M
    have hA : intFinSum (fun v => intFinSum (fun h => (f1 v * f1 ((v + h) % M)) * (f1 v * f1 ((v + h) % M))) M) M =
              L2_Z M f1 * L2_Z M f1 := by
      unfold L2_Z
      rw [← intFinSum_mul_right]
      apply intFinSum_congr M
      intro v _
      have hc : ∀ h, h < M →
          (f1 v * f1 ((v + h) % M)) * (f1 v * f1 ((v + h) % M)) =
          (f1 v * f1 v) * (f1 ((h + v) % M) * f1 ((h + v) % M)) := fun h _ => by
        rw [Nat.add_comm v h]
        grind
      rw [intFinSum_congr M hc, intFinSum_mul_left, intFinSum_mod_add_eq M hM (fun u => f1 u * f1 u) v]
    rw [hA] at hcs
    exact hcs
  -- Combine Step 1 and Step 2
  have hsq1 := int_sq_le_sq (Cyc7.int_sq_nonneg (T_poly3 M f0 f1 f2)) hstep1
  have hre1 : (L2_Z M f0 * S1) * (L2_Z M f0 * S1) = (L2_Z M f0 * L2_Z M f0) * (S1 * S1) := by grind
  rw [hre1] at hsq1
  have hcomb := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left hstep2 (Cyc7.int_sq_nonneg _))
  have hl4 : (T_poly3 M f0 f1 f2) ^ 4 =
             (T_poly3 M f0 f1 f2 * T_poly3 M f0 f1 f2) * (T_poly3 M f0 f1 f2 * T_poly3 M f0 f1 f2) := by
    simp only [Int.pow_succ, Int.pow_zero]
    grind
  have hr4 : (L2_Z M f0 * L2_Z M f0) * ((L2_Z M f1 * L2_Z M f1) * intFinSum (fun v => intFinSum (fun h => K v h * K v h) M) M) =
             (L2_Z M f0 * L2_Z M f0) * (L2_Z M f1 * L2_Z M f1) * intFinSum (fun v => intFinSum (fun h => K v h * K v h) M) M := by
    grind
  rw [hl4, ← hr4]
  exact hcomb

end Erdos142.S3PolySzemerediSquareDiff
