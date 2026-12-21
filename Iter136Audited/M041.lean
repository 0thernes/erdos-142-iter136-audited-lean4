set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M041 — Exact `F_7^n` Gowers `U^3` Shift-Coupling Energy Inequality over `Z[ζ_7]`

- **Original atlas filename:** `F7_Gowers_U3_ShiftCoupling.lean`
- **Namespace:** `Erdos142.F7ShiftCoupling`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to tactic-level and API issues (Lean 4.36.0 semicolon-in-`by` parsing,
`Int.le_total 1 T` boundary case in quadratic discriminants, `let`-bound target
rewrites, `Int.ofNat_pos` vs. `Int.natCast_pos`, missing `n` argument in `f7Add_comm`,
nonlinear `mod 7` arithmetic in `f7Dot_add_right`/`f7Dot_neg_right`, `simp` closing
`conj_conj` early, and `intFinSum_swap`/`c7FinSum_swap` zero-case rewrites).
No mathematical defects were found in any of the 84 original theorem statements.
All 84 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by three supplementary sharpness and
non-vacuity theorems (`Cyc7.tr_mul_conj_sq_le_sharp`, `f7_shift_coupling_energy_sharp`,
and `nonvacuity_f7_u3_energy`).

**Exact formal boundary:** This module machine-checks, for every dimension `n : Nat`,
every integer-valued function `f : Nat → Int` with `-1 <= f x <= 1` on `x < 7^n`, and
every frequency selector `phi : Nat → Nat`:
1. Exact `Z[ζ_7]` cyclotomic ring arithmetic, 21-square positive semidefiniteness of the
   Galois norm `galoisNorm u = (1/2) tr(u * conj u)`, the sub-multiplicative bound
   `galoisNorm (u * u) <= galoisNorm u ^ 2`, and 1D/2D exact trace Cauchy-Schwarz
   (with exact equality `36 = 36` at `u = v = 1`).
2. `F_7^n` coordinatewise arithmetic, character orthogonality, Parseval
   `∑_γ galoisNorm(hat f(γ)) = 3 * 7^n * L2(f)`, and the `U^2 = l^4` identity
   `∑_γ galoisNorm(hat f(γ)^2) = 3 * 7^n * U2(f)`.
3. The exact shift-coupling energy identity `f7_shift_coupling_W_identity`, the sharp
   constant-81 shift-coupling inequality
   `(specSumPhi7 n f phi)^4 <= 81 * (7^n)^3 * L2(f)^6 * derivGraphEnergy7 n phi`
   (attaining exact equality `81 * (7^n)^12` at `f ≡ 1`, `phi ≡ 0` for every `n`),
   and the greedy argmax Gowers `U^3` derivative-graph energy lower bound
   `∃ phi, (∀ h, phi h < 7^n) ∧ (U3(f))^4 <= 81 * (7^n)^7 * L2(f)^6 * derivGraphEnergy7 n phi`.

This formalizes the classical Gowers (1998/2001) / Green-Tao (2008) Cauchy-Schwarz
shift-coupling step in `F_7^n` using exact integer arithmetic over `Z[ζ_7]`. It does
not formalize Balog-Szemerédi-Gowers, Freiman-Ruzsa, symmetry/integration of linear
maps into quadratic phases, or the full `U^3` inverse theorem, nor does it prove
bounds on 4-AP or 5-AP free sets or integer `r_k(N)`.
-/

namespace Erdos142.F7ShiftCoupling

/-! ### Part 1: Exact `Z[ζ_7]` Ring, 21-Square Norm & Trace Cauchy-Schwarz -/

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

def galois2 (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a3, u.a4 - u.a3, u.a1 - u.a3, u.a5 - u.a3, u.a2 - u.a3, -u.a3⟩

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

private theorem mul_four_shuffle (x1 y1 x2 y2 : Cyc7) :
    mul (mul x1 y1) (mul x2 y2) = mul (mul x1 x2) (mul y1 y2) := by
  calc mul (mul x1 y1) (mul x2 y2)
      = mul x1 (mul y1 (mul x2 y2)) := mul_assoc x1 y1 (mul x2 y2)
    _ = mul x1 (mul (mul y1 x2) y2) := by rw [← mul_assoc y1 x2 y2]
    _ = mul x1 (mul (mul x2 y1) y2) := by rw [mul_comm y1 x2]
    _ = mul x1 (mul x2 (mul y1 y2)) := by rw [mul_assoc x2 y1 y2]
    _ = mul (mul x1 x2) (mul y1 y2) := (mul_assoc x1 x2 (mul y1 y2)).symm

theorem conj_add (u v : Cyc7) : conj (add u v) = add (conj u) (conj v) := by
  cases u; cases v; simp [conj, add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc7) : conj (conj u) = u := by
  cases u; simp [conj]

theorem tr_add (u v : Cyc7) : tr (add u v) = tr u + tr v := by
  cases u; cases v; simp [tr, add]; omega

theorem tr_conj (u : Cyc7) : tr (conj u) = tr u := by
  cases u; simp [tr, conj]; omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc7) : tr (mul u (conj u)) = 2 * galoisNorm u := by
  cases u; unfold tr galoisNorm mul conj; dsimp only; grind

theorem tr_ofInt_mul (c : Int) (u : Cyc7) : tr (mul (ofInt c) u) = c * tr u := by
  cases u; unfold tr mul ofInt; dsimp only; grind

theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 3 * (c * c) := by
  unfold galoisNorm mul conj ofInt; dsimp only; grind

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

theorem galoisNorm_conj (u : Cyc7) : galoisNorm (conj u) = galoisNorm u := by
  unfold galoisNorm; rw [conj_conj, mul_comm]

theorem galoisNorm_mul_conj_eq_sq (u : Cyc7) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj, mul_comm (conj u) u, mul_four_shuffle]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc7) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = 2 * galoisNorm (mul u (galois2 u)) := by
    cases u; unfold galoisNorm mul conj galois2; dsimp only; grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

/-- Exact quadratic expansion of `galoisNorm (a • u + b • v)` in `Z[ζ_7]`. -/
theorem galoisNorm_lincomb (a b : Int) (u v : Cyc7) :
    galoisNorm (add (smul a u) (smul b v)) =
      (a * a) * galoisNorm u + (a * b) * tr (mul u (conj v)) + (b * b) * galoisNorm v := by
  cases u; cases v; unfold galoisNorm tr add smul mul conj; dsimp only; grind

/-- **EXACT 1D `Z[ζ_7]` TRACE CAUCHY-SCHWARZ (EXACT EQUALITY `36 = 36` AT `u = v = 1`)**: -/
theorem tr_mul_conj_sq_le (u v : Cyc7) :
    tr (mul u (conj v)) * tr (mul u (conj v)) <= 4 * galoisNorm u * galoisNorm v := by
  let A := galoisNorm u
  let B := galoisNorm v
  let T := tr (mul u (conj v))
  have hA : 0 <= A := galoisNorm_nonneg u
  have hB : 0 <= B := galoisNorm_nonneg v
  by_cases hB0 : B = 0
  · have hq2 := galoisNorm_nonneg (add (smul 1 u) (smul (-(A + 1) * T) v))
    rw [galoisNorm_lincomb] at hq2
    change 0 <= (1 * 1) * A + (1 * (-(A + 1) * T)) * T + ((-(A + 1) * T) * (-(A + 1) * T)) * B at hq2
    simp only [hB0, Int.mul_zero, Int.add_zero] at hq2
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
        have hm : (A + 1) * 1 <= (A + 1) * (T * T) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : (1 * 1) * A + (1 * (-(A + 1) * T)) * T = A - (A + 1) * (T * T) := by grind
        rw [hre] at hq2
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
      have hneg : B * (4 * A * B - T * T) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

/-- Exact sharpness of `tr_mul_conj_sq_le` at `u = v = 1` (`36 = 36`). -/
theorem tr_mul_conj_sq_le_sharp :
    tr (mul one (conj one)) * tr (mul one (conj one)) = 4 * galoisNorm one * galoisNorm one ∧
    tr (mul one (conj one)) * tr (mul one (conj one)) = 36 :=
  ⟨rfl, rfl⟩

def zetaPow (r : Nat) : Cyc7 :=
  match r % 7 with
  | 0 => one
  | 1 => z1
  | 2 => z2
  | 3 => z3
  | 4 => z4
  | 5 => z5
  | _ => z6

theorem zetaPow_mod (r : Nat) : zetaPow (r % 7) = zetaPow r := by
  unfold zetaPow; simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 7, conj (zetaPow r.val) = zetaPow (7 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (6 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 7, Nat.mod_lt r (by omega)⟩
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (6 * r), ← zetaPow_mod (7 - r % 7)]
  have hm : (7 - r % 7) % 7 = (6 * r) % 7 := by omega
  rw [hm]

theorem zetaPow_mul_conj (r : Nat) : mul (zetaPow r) (conj (zetaPow r)) = one := by
  rw [zetaPow_conj, ← zetaPow_add]
  have h7 : (r + 6 * r) % 7 = 0 := by omega
  rw [← zetaPow_mod, h7]
  rfl

end Cyc7

/-! ### Part 2: Finite Sums, Zero-Induction 2D Trace CS & `F_7^n` Harmonic Analysis -/

private theorem natCast_pow7 : ∀ n : Nat, ((7 ^ n : Nat) : Int) = (7 : Int) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Int.natCast_mul, natCast_pow7 n, Int.pow_succ]
    rfl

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

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_sub f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_right c f k]; grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum, intFinSum_const c k]; grind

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

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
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

theorem int_sq_le_sq {a b : Int} (ha : 0 <= a) (hab : a <= b) : a * a <= b * b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab (by omega))

theorem int_sq_le_one {x : Int} (hlo : -1 <= x) (hhi : x <= 1) : x * x <= 1 := by
  have h1 : 0 <= (1 - x) * (1 + x) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- **ZERO-INDUCTION 2D `Z[ζ_7]` TRACE CAUCHY-SCHWARZ** (exact discriminant proof, zero induction): -/
theorem c7_trace_cs_2d (u v : Nat → Nat → Cyc7) (m k : Nat) :
    let T := intFinSum (fun i => intFinSum (fun j => Cyc7.tr (Cyc7.mul (u i j) (Cyc7.conj (v i j)))) k) m
    let A := intFinSum (fun i => intFinSum (fun j => Cyc7.galoisNorm (u i j)) k) m
    let B := intFinSum (fun i => intFinSum (fun j => Cyc7.galoisNorm (v i j)) k) m
    T * T <= 4 * A * B := by
  dsimp only
  let T := intFinSum (fun i => intFinSum (fun j => Cyc7.tr (Cyc7.mul (u i j) (Cyc7.conj (v i j)))) k) m
  let A := intFinSum (fun i => intFinSum (fun j => Cyc7.galoisNorm (u i j)) k) m
  let B := intFinSum (fun i => intFinSum (fun j => Cyc7.galoisNorm (v i j)) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => Cyc7.galoisNorm_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => Cyc7.galoisNorm_nonneg _))
  have hquad : ∀ a b : Int, 0 <= (a * a) * A + (a * b) * T + (b * b) * B := by
    intro a b
    have hnn : 0 <= intFinSum (fun i => intFinSum (fun j =>
        Cyc7.galoisNorm (Cyc7.add (Cyc7.smul a (u i j)) (Cyc7.smul b (v i j)))) k) m :=
      intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => Cyc7.galoisNorm_nonneg _))
    have hexp : intFinSum (fun i => intFinSum (fun j =>
        Cyc7.galoisNorm (Cyc7.add (Cyc7.smul a (u i j)) (Cyc7.smul b (v i j)))) k) m =
        (a * a) * A + (a * b) * T + (b * b) * B := by
      have h1 : ∀ i, i < m → intFinSum (fun j =>
          Cyc7.galoisNorm (Cyc7.add (Cyc7.smul a (u i j)) (Cyc7.smul b (v i j)))) k =
          (a * a) * intFinSum (fun j => Cyc7.galoisNorm (u i j)) k +
          (a * b) * intFinSum (fun j => Cyc7.tr (Cyc7.mul (u i j) (Cyc7.conj (v i j)))) k +
          (b * b) * intFinSum (fun j => Cyc7.galoisNorm (v i j)) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => Cyc7.galoisNorm_lincomb a b (u i j) (v i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m h1, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [hexp] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have hq := hquad 1 (-(A + 1) * T)
    simp only [hB0, Int.mul_zero, Int.add_zero] at hq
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
        have hm : (A + 1) * 1 <= (A + 1) * (T * T) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : (1 * 1) * A + (1 * (-(A + 1) * T)) * T = A - (A + 1) * (T * T) := by grind
        rw [hre] at hq
        omega
    change T * T <= 4 * A * B
    rw [hT0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have hq := hquad (2 * B) (-T)
    have hid : ((2 * B) * (2 * B)) * A + ((2 * B) * (-T)) * T + ((-T) * (-T)) * B =
               B * (4 * A * B - T * T) := by grind
    rw [hid] at hq
    change T * T <= 4 * A * B
    by_cases hle : T * T <= 4 * A * B
    · exact hle
    · exfalso
      have hneg : B * (4 * A * B - T * T) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

/-- Zero-induction 2D integer Cauchy-Schwarz (via quadratic discriminant). -/
theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
    S * S <= (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
             (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  dsimp only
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
      have h1 : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m h1, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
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

private theorem c7FinSum_ofInt (F : Nat → Int) :
    ∀ k, c7FinSum (fun i => Cyc7.ofInt (F i)) k = Cyc7.ofInt (intFinSum F k)
  | 0 => rfl
  | k + 1 => by
    simp only [c7FinSum, intFinSum]
    rw [c7FinSum_ofInt F k]
    simp [Cyc7.ofInt, Cyc7.add]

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
    cases c7FinSum (fun q => f (0 + 7 * q)) m; cases c7FinSum (fun q => f (1 + 7 * q)) m
    cases c7FinSum (fun q => f (2 + 7 * q)) m; cases c7FinSum (fun q => f (3 + 7 * q)) m
    cases c7FinSum (fun q => f (4 + 7 * q)) m; cases c7FinSum (fun q => f (5 + 7 * q)) m
    cases c7FinSum (fun q => f (6 + 7 * q)) m
    cases f (7 * m); cases f (7 * m + 1); cases f (7 * m + 2); cases f (7 * m + 3)
    cases f (7 * m + 4); cases f (7 * m + 5); cases f (7 * m + 6)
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

def chi7 (n a x : Nat) : Cyc7 := Cyc7.zetaPow (f7Dot n a x)

private theorem f7Neg_lt : ∀ n x, f7Neg n x < 7 ^ n
  | 0, _ => by simp [f7Neg]
  | n + 1, x => by
    simp only [f7Neg, Nat.pow_succ]
    have ih := f7Neg_lt n (x / 7)
    omega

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

theorem f7Add_sub_cancel (n z x : Nat) (hz : z < 7 ^ n) : f7Add n x (f7Sub n z x) = z := by
  unfold f7Sub
  rw [f7Add_comm n z (f7Neg n x), ← f7Add_assoc, f7Add_neg_self, f7Add_comm, f7Add_zero_right n z hz]

theorem f7Sub_eq_zero_iff (n a b : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) : f7Sub n a b = 0 ↔ a = b := by
  constructor
  · intro h0
    have h1 := f7Add_sub_cancel n a b ha
    rw [h0, f7Add_zero_right n b hb] at h1
    exact h1.symm
  · intro heq
    subst heq
    exact f7Add_neg_self n a

theorem f7Neg_add : ∀ n x y, f7Neg n (f7Add n x y) = f7Add n (f7Neg n x) (f7Neg n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add, f7Neg]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    have hm1 : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd1 : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    have hm2 : ((7 - y % 7) % 7 + 7 * f7Neg n (y / 7)) % 7 = (7 - y % 7) % 7 := by omega
    have hd2 : ((7 - y % 7) % 7 + 7 * f7Neg n (y / 7)) / 7 = f7Neg n (y / 7) := by omega
    rw [hm, hd, hm1, hd1, hm2, hd2, f7Neg_add n (x / 7) (y / 7)]
    omega

theorem f7Sub_add_cancel_right (n a b t : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) :
    f7Sub n (f7Add n a t) (f7Add n b t) = f7Sub n a b := by
  have _ := ha
  have _ := hb
  unfold f7Sub
  rw [f7Neg_add]
  calc f7Add n (f7Add n a t) (f7Add n (f7Neg n b) (f7Neg n t))
      = f7Add n a (f7Add n t (f7Add n (f7Neg n b) (f7Neg n t))) := f7Add_assoc n a t _
    _ = f7Add n a (f7Add n t (f7Add n (f7Neg n t) (f7Neg n b))) := by rw [f7Add_comm n (f7Neg n b) (f7Neg n t)]
    _ = f7Add n a (f7Add n (f7Add n t (f7Neg n t)) (f7Neg n b)) := by rw [← f7Add_assoc n t (f7Neg n t) (f7Neg n b)]
    _ = f7Add n a (f7Add n 0 (f7Neg n b)) := by rw [f7Add_neg_self]
    _ = f7Add n a (f7Add n (f7Neg n b) 0) := by rw [f7Add_comm n 0 (f7Neg n b)]
    _ = f7Add n a (f7Neg n b) := by rw [f7Add_zero_right n (f7Neg n b) (f7Neg_lt n b)]

theorem f7Dot_comm : ∀ n a x, f7Dot n a x = f7Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_comm n (a / 7) (x / 7), Nat.mul_comm (a % 7) (x % 7)]

private theorem mod7_mul_add (a b c d e : Nat) :
    (a * ((b + c) % 7) + (d + e) % 7) % 7 = ((a * b + d) % 7 + (a * c + e) % 7) % 7 := by
  have h1 : (a * ((b + c) % 7)) % 7 = (a * (b + c)) % 7 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  calc (a * ((b + c) % 7) + (d + e) % 7) % 7
      = ((a * ((b + c) % 7)) % 7 + ((d + e) % 7) % 7) % 7 := Nat.add_mod _ _ 7
    _ = ((a * (b + c)) % 7 + (d + e) % 7) % 7 := by rw [h1, Nat.mod_mod]
    _ = (a * (b + c) + (d + e)) % 7 := (Nat.add_mod _ _ 7).symm
    _ = ((a * b + d) + (a * c + e)) % 7 := by congr 1; grind
    _ = ((a * b + d) % 7 + (a * c + e) % 7) % 7 := Nat.add_mod _ _ 7

private theorem mod7_mul_neg (a x d : Nat) (hx : x < 7) :
    (a * ((7 - x) % 7) + (6 * d) % 7) % 7 = (6 * ((a * x + d) % 7)) % 7 := by
  have hneg : (7 - x) % 7 = (6 * x) % 7 := by omega
  have h1 : (a * ((6 * x) % 7)) % 7 = (a * (6 * x)) % 7 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (6 * ((a * x + d) % 7)) % 7 = (6 * (a * x + d)) % 7 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  calc (a * ((7 - x) % 7) + (6 * d) % 7) % 7
      = (a * ((6 * x) % 7) + (6 * d) % 7) % 7 := by rw [hneg]
    _ = ((a * ((6 * x) % 7)) % 7 + ((6 * d) % 7) % 7) % 7 := Nat.add_mod _ _ 7
    _ = ((a * (6 * x)) % 7 + (6 * d) % 7) % 7 := by rw [h1, Nat.mod_mod]
    _ = (a * (6 * x) + 6 * d) % 7 := (Nat.add_mod _ _ 7).symm
    _ = (6 * (a * x + d)) % 7 := by congr 1; grind
    _ = (6 * ((a * x + d) % 7)) % 7 := h2.symm

theorem f7Dot_add_right : ∀ n a x y, f7Dot n a (f7Add n x y) = (f7Dot n a x + f7Dot n a y) % 7
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f7Add, f7Dot]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hm, hd, f7Dot_add_right n (a / 7) (x / 7) (y / 7)]
    exact mod7_mul_add (a % 7) (x % 7) (y % 7) (f7Dot n (a / 7) (x / 7)) (f7Dot n (a / 7) (y / 7))

theorem f7Dot_neg_right : ∀ n a x, f7Dot n a (f7Neg n x) = (6 * f7Dot n a x) % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Neg, f7Dot]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Dot_neg_right n (a / 7) (x / 7)]
    exact mod7_mul_neg (a % 7) (x % 7) (f7Dot n (a / 7) (x / 7)) (Nat.mod_lt x (by omega))

theorem chi7_comm (n a x : Nat) : chi7 n a x = chi7 n x a := by
  unfold chi7; rw [f7Dot_comm]

theorem chi7_add_right (n a x y : Nat) : chi7 n a (f7Add n x y) = Cyc7.mul (chi7 n a x) (chi7 n a y) := by
  unfold chi7; rw [f7Dot_add_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]

theorem chi7_conj (n a x : Nat) : Cyc7.conj (chi7 n a x) = chi7 n a (f7Neg n x) := by
  unfold chi7; rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]

theorem chi7_sub_left (n a b x : Nat) : chi7 n (f7Sub n a b) x = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n b x)) := by
  rw [chi7_comm, chi7_comm n a x, chi7_comm n b x, f7Sub, chi7_add_right, chi7_conj]

theorem chi7_sub_right (n a x y : Nat) : chi7 n a (f7Sub n x y) = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n a y)) := by
  rw [f7Sub, chi7_add_right, chi7_conj]

theorem intFinSum_f7Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f7Add n x t)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f, t => by simp [intFinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, intFinSum_base7_split, intFinSum_base7_split]
    have hin : ∀ r, r < 7 → intFinSum (fun q => f (f7Add (n + 1) (r + 7 * q) t)) (7 ^ n) =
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

private theorem c7FinSum_f7Add_eq :
    ∀ n (g : Nat → Cyc7) (t : Nat), c7FinSum (fun u => g (f7Add n u t)) (7 ^ n) = c7FinSum g (7 ^ n)
  | 0, g, t => by simp [c7FinSum, f7Add]
  | n + 1, g, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    rw [h7, c7FinSum_base7_split, c7FinSum_base7_split]
    have hin : ∀ r, r < 7 → c7FinSum (fun u => g (f7Add (n + 1) (r + 7 * u) t)) (7 ^ n) =
                            c7FinSum (fun u => g ((r + t % 7) % 7 + 7 * u)) (7 ^ n) := by
      intro r hr
      have hc : ∀ u, u < 7 ^ n →
          g (f7Add (n + 1) (r + 7 * u) t) = g ((r + t % 7) % 7 + 7 * f7Add n u (t / 7)) := by
        intro u _
        simp only [f7Add]
        have hm : (r + 7 * u) % 7 = r := by omega
        have hd : (r + 7 * u) / 7 = u := by omega
        rw [hm, hd]
      rw [c7FinSum_congr (7 ^ n) hc]
      exact c7FinSum_f7Add_eq n (fun u => g ((r + t % 7) % 7 + 7 * u)) (t / 7)
    rw [c7FinSum_congr 7 hin]
    let S : Nat → Cyc7 := fun r => c7FinSum (fun u => g (r + 7 * u)) (7 ^ n)
    have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    change c7FinSum (fun r => S ((r + t % 7) % 7)) 7 = c7FinSum S 7
    match ht with
    | Or.inl h0 => simp [h0, c7FinSum]
    | Or.inr (Or.inl h1) =>
      simp only [h1, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) =>
      simp only [h4, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) =>
      simp only [h5, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) =>
      simp only [h6, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem chi7_sum_single_1d :
    ∀ d : Fin 7, c7FinSum (fun r => Cyc7.zetaPow (d.val * r)) 7 = if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

theorem chi7_sum_single :
    ∀ n c, c < 7 ^ n → c7FinSum (fun x => chi7 n c x) (7 ^ n) = if c = 0 then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero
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
    rw [c7FinSum_congr 7 hsplit, c7FinSum_mul_right, chi7_sum_single n (c / 7) (by rw [Nat.pow_succ] at hc; omega)]
    have h1d := chi7_sum_single_1d ⟨c % 7, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 7 = 0
    · by_cases hcd : c / 7 = 0
      · have hc0 : c = 0 := by omega
        subst hc0
        have hp : (7 : Int) * (7 ^ n : Int) = (7 ^ (n + 1) : Int) := by rw [Int.pow_succ]; grind
        simp [Cyc7.ofInt, Cyc7.mul, hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

def f7Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f7Add n x h)
def L2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (7 ^ n)
def U1_f7 (n : Nat) (f : Nat → Int) : Int := let s := intFinSum f (7 ^ n); s * s
def U2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U1_f7 n (f7Deriv n f h)) (7 ^ n)
def U3_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f7 n (f7Deriv n f h)) (7 ^ n)

def hat7Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x)) (7 ^ n)

theorem f7_parseval_int (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam)) (7 ^ n) = 3 * (7 ^ n : Int) * L2_f7 n f := by
  let M := 7 ^ n
  have hpl : c7FinSum (fun gam => Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))) M =
             Cyc7.ofInt ((7 ^ n : Int) * L2_f7 n f) := by
    have hexp : ∀ gam, gam < M →
        Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)) =
        c7FinSum (fun x => c7FinSum (fun y => Cyc7.mul (Cyc7.ofInt (f x * f y)) (chi7 n gam (f7Sub n x y))) M) M := by
      intro gam _
      unfold hat7Int
      rw [c7FinSum_conj, ← c7FinSum_mul_right]
      apply c7FinSum_congr M; intro x _
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr M; intro y _
      rw [Cyc7.conj_mul, chi7_sub_right]
      have hcf : Cyc7.conj (Cyc7.ofInt (f y)) = Cyc7.ofInt (f y) := by simp [Cyc7.ofInt, Cyc7.conj]
      have hmf : Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.ofInt (f y)) = Cyc7.ofInt (f x * f y) := by simp [Cyc7.ofInt, Cyc7.mul]
      rw [hcf, ← hmf, Cyc7.mul_four_shuffle]
    rw [c7FinSum_congr M hexp, c7FinSum_swap]
    have hsw : ∀ x, x < M →
        c7FinSum (fun gam => c7FinSum (fun y => Cyc7.mul (Cyc7.ofInt (f x * f y)) (chi7 n gam (f7Sub n x y))) M) M =
        c7FinSum (fun y => c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (f x * f y)) (chi7 n gam (f7Sub n x y))) M) M :=
      fun _ _ => c7FinSum_swap _ M M
    rw [c7FinSum_congr M hsw]
    have hdiag : ∀ x, x < M →
        c7FinSum (fun y => c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (f x * f y)) (chi7 n gam (f7Sub n x y))) M) M =
        Cyc7.ofInt ((7 ^ n : Int) * (f x * f x)) := by
      intro x hx
      have hy_e : ∀ y, y < M →
          c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (f x * f y)) (chi7 n gam (f7Sub n x y))) M =
          if y = x then Cyc7.ofInt ((7 ^ n : Int) * (f x * f x)) else Cyc7.zero := by
        intro y hy
        rw [c7FinSum_mul_left]
        have hc : ∀ gam, gam < M → chi7 n gam (f7Sub n x y) = chi7 n (f7Sub n x y) gam := fun gam _ => chi7_comm n gam _
        rw [c7FinSum_congr M hc, chi7_sum_single n (f7Sub n x y) (f7Add_lt n _ _)]
        by_cases heq : y = x
        · subst heq
          simp [f7Add_neg_self, f7Sub, Cyc7.ofInt, Cyc7.mul]
          grind
        · have hnz : f7Sub n x y ≠ 0 := fun h0 => heq ((f7Sub_eq_zero_iff n x y hx hy).mp h0).symm
          simp [heq, hnz, Cyc7.mul_zero]
      rw [c7FinSum_congr M hy_e, c7FinSum_indicator (fun _ => Cyc7.ofInt ((7 ^ n : Int) * (f x * f x))) x M hx]
    rw [c7FinSum_congr M hdiag, c7FinSum_ofInt, intFinSum_mul_left]
    rfl
  have htr := congrArg Cyc7.tr hpl
  rw [c7FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))) M =
            2 * intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam)) M := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M; intro gam _
    exact Cyc7.tr_mul_conj_eq_2gnorm _
  rw [hl] at htr
  simp [Cyc7.ofInt, Cyc7.tr] at htr
  dsimp only [M] at htr
  have h6 : 6 * ((7 ^ n : Int) * L2_f7 n f) = 2 * (3 * (7 ^ n : Int) * L2_f7 n f) := by grind
  omega

theorem f7_u2_eq_l4_int (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc7.galoisNorm (Cyc7.mul (hat7Int n f gam) (hat7Int n f gam))) (7 ^ n) =
      3 * (7 ^ n : Int) * U2_f7 n f := by
  let M := 7 ^ n
  have hpl : c7FinSum (fun gam => Cyc7.mul (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))
                                           (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))) M =
             Cyc7.ofInt ((7 ^ n : Int) * U2_f7 n f) := by
    have hcorr_hat : ∀ gam, gam < M →
        Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)) =
        c7FinSum (fun h => Cyc7.mul (Cyc7.ofInt (intFinSum (fun x => f7Deriv n f h x) M)) (Cyc7.conj (chi7 n gam h))) M := by
      intro gam _
      unfold hat7Int
      rw [c7FinSum_conj, ← c7FinSum_mul_right]
      have h1 : ∀ x, x < M →
          Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x))
                   (c7FinSum (fun y => Cyc7.conj (Cyc7.mul (Cyc7.ofInt (f y)) (chi7 n gam y))) M) =
          c7FinSum (fun h => Cyc7.mul (Cyc7.ofInt (f7Deriv n f h x)) (Cyc7.conj (chi7 n gam h))) M := by
        intro x _
        rw [← c7FinSum_mul_left]
        have hsh : c7FinSum (fun y => Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x))
                                               (Cyc7.conj (Cyc7.mul (Cyc7.ofInt (f y)) (chi7 n gam y)))) M =
                   c7FinSum (fun h => Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x))
                                               (Cyc7.conj (Cyc7.mul (Cyc7.ofInt (f (f7Add n x h))) (chi7 n gam (f7Add n x h))))) M := by
          rw [← c7FinSum_f7Add_eq n (fun y => Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x))
                (Cyc7.conj (Cyc7.mul (Cyc7.ofInt (f y)) (chi7 n gam y)))) x]
          apply c7FinSum_congr M; intro h _
          rw [f7Add_comm]
        rw [hsh]
        apply c7FinSum_congr M; intro h _
        rw [Cyc7.conj_mul, chi7_add_right, Cyc7.conj_mul]
        have hcf : Cyc7.conj (Cyc7.ofInt (f (f7Add n x h))) = Cyc7.ofInt (f (f7Add n x h)) := by
          simp [Cyc7.ofInt, Cyc7.conj]
        have hmf : Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.ofInt (f (f7Add n x h))) = Cyc7.ofInt (f7Deriv n f h x) := by
          unfold f7Deriv; simp [Cyc7.ofInt, Cyc7.mul]
        rw [hcf, ← hmf, Cyc7.mul_four_shuffle, ← Cyc7.mul_assoc (chi7 n gam x),
            show Cyc7.mul (chi7 n gam x) (Cyc7.conj (chi7 n gam x)) = Cyc7.one from Cyc7.zetaPow_mul_conj _,
            Cyc7.one_mul]
      rw [c7FinSum_congr M h1, c7FinSum_swap]
      apply c7FinSum_congr M; intro h _
      rw [c7FinSum_mul_right, c7FinSum_ofInt]
    let D : Nat → Int := fun h => intFinSum (fun x => f7Deriv n f h x) M
    have hexp : ∀ gam, gam < M →
        Cyc7.mul (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))
                 (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))) =
        c7FinSum (fun h1 => c7FinSum (fun h2 => Cyc7.mul (Cyc7.ofInt (D h1 * D h2)) (chi7 n gam (f7Sub n h2 h1))) M) M := by
      intro gam hgam
      have hconj_self : Cyc7.conj (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))) =
                        Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)) := by
        rw [Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
      conv => lhs; arg 2; rw [← hconj_self]
      rw [hcorr_hat gam hgam, c7FinSum_conj, ← c7FinSum_mul_right]
      apply c7FinSum_congr M; intro h1 _
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr M; intro h2 _
      rw [Cyc7.conj_mul, Cyc7.conj_conj, chi7_sub_right]
      have hcD : Cyc7.conj (Cyc7.ofInt (D h2)) = Cyc7.ofInt (D h2) := by simp [Cyc7.ofInt, Cyc7.conj]
      have hmD : Cyc7.mul (Cyc7.ofInt (D h1)) (Cyc7.ofInt (D h2)) = Cyc7.ofInt (D h1 * D h2) := by
        simp [Cyc7.ofInt, Cyc7.mul]
      rw [hcD, ← hmD, Cyc7.mul_four_shuffle, Cyc7.mul_comm (Cyc7.conj (chi7 n gam h1))]
    rw [c7FinSum_congr M hexp, c7FinSum_swap]
    have hsw : ∀ h1, h1 < M →
        c7FinSum (fun gam => c7FinSum (fun h2 => Cyc7.mul (Cyc7.ofInt (D h1 * D h2)) (chi7 n gam (f7Sub n h2 h1))) M) M =
        c7FinSum (fun h2 => c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (D h1 * D h2)) (chi7 n gam (f7Sub n h2 h1))) M) M :=
      fun _ _ => c7FinSum_swap _ M M
    rw [c7FinSum_congr M hsw]
    have hdiag : ∀ h1, h1 < M →
        c7FinSum (fun h2 => c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (D h1 * D h2)) (chi7 n gam (f7Sub n h2 h1))) M) M =
        Cyc7.ofInt ((7 ^ n : Int) * U1_f7 n (f7Deriv n f h1)) := by
      intro h1 hh1
      have h2e : ∀ h2, h2 < M →
          c7FinSum (fun gam => Cyc7.mul (Cyc7.ofInt (D h1 * D h2)) (chi7 n gam (f7Sub n h2 h1))) M =
          if h2 = h1 then Cyc7.ofInt ((7 ^ n : Int) * U1_f7 n (f7Deriv n f h1)) else Cyc7.zero := by
        intro h2 hh2
        rw [c7FinSum_mul_left]
        have hc : ∀ gam, gam < M → chi7 n gam (f7Sub n h2 h1) = chi7 n (f7Sub n h2 h1) gam :=
          fun gam _ => chi7_comm n gam _
        rw [c7FinSum_congr M hc, chi7_sum_single n (f7Sub n h2 h1) (f7Add_lt n _ _)]
        by_cases heq : h2 = h1
        · subst heq
          simp [f7Sub, f7Add_neg_self, Cyc7.ofInt, Cyc7.mul, U1_f7, D]
          grind
        · have hnz : f7Sub n h2 h1 ≠ 0 := fun h0 => heq ((f7Sub_eq_zero_iff n h2 h1 hh2 hh1).mp h0)
          simp [heq, hnz, Cyc7.mul_zero]
      rw [c7FinSum_congr M h2e, c7FinSum_indicator (fun _ => Cyc7.ofInt ((7 ^ n : Int) * U1_f7 n (f7Deriv n f h1))) h1 M hh1]
    rw [c7FinSum_congr M hdiag, c7FinSum_ofInt, intFinSum_mul_left]
    rfl
  have htr := congrArg Cyc7.tr hpl
  rw [c7FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))
                                                    (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))))) M =
            2 * intFinSum (fun gam => Cyc7.galoisNorm (Cyc7.mul (hat7Int n f gam) (hat7Int n f gam))) M := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M; intro gam _
    have hcs : Cyc7.conj (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))) =
               Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)) := by
      rw [Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
    conv => lhs; arg 1; arg 2; rw [← hcs]
    rw [Cyc7.tr_mul_conj_eq_2gnorm, Cyc7.galoisNorm_mul_conj_eq_sq]
  rw [hl] at htr
  simp [Cyc7.ofInt, Cyc7.tr] at htr
  dsimp only [M] at htr
  have h6 : 6 * ((7 ^ n : Int) * U2_f7 n f) = 2 * (3 * (7 ^ n : Int) * U2_f7 n f) := by grind
  omega

/-! ### Part 3: Exact `F_7^n` Shift-Coupling Energy Identity & Main Theorems -/

/-- Exact 2D additive energy of the derivative-graph `{(h, φ(h)) : h < 7^n}` in `F_7^n × F_7^n`. -/
def diffMult7 (n : Nat) (phi : Nat → Nat) (k r : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 =>
    if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi h1) (phi h2) = r) then 1 else 0) (7 ^ n)) (7 ^ n)

def derivGraphEnergy7 (n : Nat) (phi : Nat → Nat) : Int :=
  intFinSum (fun k => intFinSum (fun r => diffMult7 n phi k r * diffMult7 n phi k r) (7 ^ n)) (7 ^ n)

def specSumPhi7 (n : Nat) (f : Nat → Int) (phi : Nat → Nat) : Int :=
  intFinSum (fun h => Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))) (7 ^ n)

/-- **EXACT `F_7^n` SHIFT-COUPLING ENERGY IDENTITY**:
    Let `W(a, b) = ∑_{h < 7^n} f(a+h)f(b+h) * chi7(phi h, a - b)` in `Cyc7`.
    Then `∑_{a, b} galoisNorm (W a b) = ∑_{h1, h2} galoisNorm (hat7Int (d_{h2-h1} f) (phi h1 - phi h2))`. -/
theorem f7_shift_coupling_W_identity (n : Nat) (f : Nat → Int) (phi : Nat → Nat) :
    let M := 7 ^ n
    let W : Nat → Nat → Cyc7 := fun a b =>
      c7FinSum (fun h => Cyc7.mul (Cyc7.ofInt (f (f7Add n a h) * f (f7Add n b h))) (chi7 n (phi h) (f7Sub n a b))) M
    intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (W a b)) M) M =
      intFinSum (fun h1 => intFinSum (fun h2 =>
        Cyc7.galoisNorm (hat7Int n (f7Deriv n f (f7Sub n h2 h1)) (f7Sub n (phi h1) (phi h2)))) M) M := by
  dsimp only
  let M := 7 ^ n
  let W : Nat → Nat → Cyc7 := fun a b =>
    c7FinSum (fun h => Cyc7.mul (Cyc7.ofInt (f (f7Add n a h) * f (f7Add n b h))) (chi7 n (phi h) (f7Sub n a b))) M
  have h2 :
      2 * intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (W a b)) M) M =
      2 * intFinSum (fun h1 => intFinSum (fun h2 =>
        Cyc7.galoisNorm (hat7Int n (f7Deriv n f (f7Sub n h2 h1)) (f7Sub n (phi h1) (phi h2)))) M) M := by
    have hl : 2 * intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (W a b)) M) M =
              intFinSum (fun a => intFinSum (fun b => intFinSum (fun h1 => intFinSum (fun h2 =>
                (f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2)) *
                Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n a b))) M) M) M) M := by
      rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a _
      rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro b _
      rw [← Cyc7.tr_mul_conj_eq_2gnorm]; unfold W
      rw [c7FinSum_conj, ← c7FinSum_mul_right, c7FinSum_tr]
      apply intFinSum_congr M; intro h1 _
      rw [← c7FinSum_mul_left, c7FinSum_tr]; apply intFinSum_congr M; intro h2 _
      rw [Cyc7.conj_mul, chi7_sub_left]
      have hcf : Cyc7.conj (Cyc7.ofInt (f (f7Add n a h2) * f (f7Add n b h2))) =
                 Cyc7.ofInt (f (f7Add n a h2) * f (f7Add n b h2)) := by
        simp [Cyc7.ofInt, Cyc7.conj]
      have hmf : Cyc7.mul (Cyc7.ofInt (f (f7Add n a h1) * f (f7Add n b h1)))
                          (Cyc7.ofInt (f (f7Add n a h2) * f (f7Add n b h2))) =
                 Cyc7.ofInt ((f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2))) := by
        simp [Cyc7.ofInt, Cyc7.mul]
      rw [hcf, Cyc7.mul_four_shuffle, hmf, Cyc7.tr_ofInt_mul]
    have hr : 2 * intFinSum (fun h1 => intFinSum (fun h2 =>
                Cyc7.galoisNorm (hat7Int n (f7Deriv n f (f7Sub n h2 h1)) (f7Sub n (phi h1) (phi h2)))) M) M =
              intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun u => intFinSum (fun v =>
                f7Deriv n f (f7Sub n h2 h1) u * f7Deriv n f (f7Sub n h2 h1) v *
                Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n u v))) M) M) M) M := by
      rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro h1 _
      rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro h2 _
      rw [← Cyc7.tr_mul_conj_eq_2gnorm]; unfold hat7Int
      rw [c7FinSum_conj, ← c7FinSum_mul_right, c7FinSum_tr]
      apply intFinSum_congr M; intro u _
      rw [← c7FinSum_mul_left, c7FinSum_tr]; apply intFinSum_congr M; intro v _
      rw [Cyc7.conj_mul, chi7_sub_right]
      have hcf : Cyc7.conj (Cyc7.ofInt (f7Deriv n f (f7Sub n h2 h1) v)) =
                 Cyc7.ofInt (f7Deriv n f (f7Sub n h2 h1) v) := by
        simp [Cyc7.ofInt, Cyc7.conj]
      have hmf : Cyc7.mul (Cyc7.ofInt (f7Deriv n f (f7Sub n h2 h1) u))
                          (Cyc7.ofInt (f7Deriv n f (f7Sub n h2 h1) v)) =
                 Cyc7.ofInt (f7Deriv n f (f7Sub n h2 h1) u * f7Deriv n f (f7Sub n h2 h1) v) := by
        simp [Cyc7.ofInt, Cyc7.mul]
      rw [hcf, Cyc7.mul_four_shuffle, hmf, Cyc7.tr_ofInt_mul]
    rw [hl, hr]
    have hsw_ab :
        intFinSum (fun a => intFinSum (fun b => intFinSum (fun h1 => intFinSum (fun h2 =>
          (f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2)) *
          Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n a b))) M) M) M) M =
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun a => intFinSum (fun b =>
          (f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2)) *
          Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n a b))) M) M) M) M := by
      have h1 : ∀ a, a < M →
          intFinSum (fun b => intFinSum (fun h1 => intFinSum (fun h2 =>
            (f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2)) *
            Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n a b))) M) M) M =
          intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun b =>
            (f (f7Add n a h1) * f (f7Add n b h1)) * (f (f7Add n a h2) * f (f7Add n b h2)) *
            Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n a b))) M) M) M := by
        intro a _
        rw [intFinSum_swap]
        apply intFinSum_congr M; intro h1 _
        rw [intFinSum_swap]
      rw [intFinSum_congr M h1, intFinSum_swap]
      apply intFinSum_congr M; intro h1 _
      rw [intFinSum_swap]
    rw [hsw_ab]
    apply intFinSum_congr M; intro h1 _
    apply intFinSum_congr M; intro h2 hh2
    rw [← intFinSum_f7Add_eq n (fun u => intFinSum (fun v =>
      f7Deriv n f (f7Sub n h2 h1) u * f7Deriv n f (f7Sub n h2 h1) v *
      Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n u v))) M) h1]
    apply intFinSum_congr M; intro a ha
    rw [← intFinSum_f7Add_eq n (fun v =>
      f7Deriv n f (f7Sub n h2 h1) (f7Add n a h1) * f7Deriv n f (f7Sub n h2 h1) v *
      Cyc7.tr (chi7 n (f7Sub n (phi h1) (phi h2)) (f7Sub n (f7Add n a h1) v))) h1]
    apply intFinSum_congr M; intro b hb
    unfold f7Deriv
    have ea : f7Add n (f7Add n a h1) (f7Sub n h2 h1) = f7Add n a h2 := by
      rw [f7Add_assoc, f7Add_sub_cancel n h2 h1 hh2]
    have eb : f7Add n (f7Add n b h1) (f7Sub n h2 h1) = f7Add n b h2 := by
      rw [f7Add_assoc, f7Add_sub_cancel n h2 h1 hh2]
    have es : f7Sub n (f7Add n a h1) (f7Add n b h1) = f7Sub n a b :=
      f7Sub_add_cancel_right n a b h1 ha hb
    rw [ea, eb, es]
    grind
  dsimp only [M, W] at h2
  omega

/-- **MAIN M04 THEOREM 1 (SHARP CONSTANT-81 `F_7^n` SHIFT-COUPLING INEQUALITY)**:
    For EVERY `n : Nat`, EVERY `f : Nat → Int` with `-1 <= f x <= 1`, and EVERY `phi : Nat → Nat`:
      `(specSumPhi7 n f phi) ^ 4 <= 81 * (7 ^ n : Int) ^ 3 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi`. -/
theorem f7_shift_coupling_energy (n : Nat) (f : Nat → Int) (phi : Nat → Nat)
    (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) :
    (specSumPhi7 n f phi) ^ 4 <=
      81 * (7 ^ n : Int) ^ 3 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi := by
  let M := 7 ^ n
  let W : Nat → Nat → Cyc7 := fun a b =>
    c7FinSum (fun h => Cyc7.mul (Cyc7.ofInt (f (f7Add n a h) * f (f7Add n b h))) (chi7 n (phi h) (f7Sub n a b))) M
  have hS_eq : 2 * specSumPhi7 n f phi =
      intFinSum (fun a => intFinSum (fun b =>
        Cyc7.tr (Cyc7.mul (Cyc7.ofInt (f a * f b)) (Cyc7.conj (Cyc7.conj (W a b))))) M) M := by
    unfold specSumPhi7
    rw [← intFinSum_mul_left]
    have h1 : ∀ h, h < M → 2 * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h)) =
        intFinSum (fun a => intFinSum (fun b =>
          (f a * f b) * (f (f7Add n a h) * f (f7Add n b h)) * Cyc7.tr (chi7 n (phi h) (f7Sub n a b))) M) M := by
      intro h _
      rw [← Cyc7.tr_mul_conj_eq_2gnorm]; unfold hat7Int
      rw [c7FinSum_conj, ← c7FinSum_mul_right, c7FinSum_tr]
      apply intFinSum_congr M; intro a _
      rw [← c7FinSum_mul_left, c7FinSum_tr]
      apply intFinSum_congr M; intro b _
      rw [Cyc7.conj_mul, chi7_sub_right]
      have hcf : Cyc7.conj (Cyc7.ofInt (f7Deriv n f h b)) = Cyc7.ofInt (f7Deriv n f h b) := by
        simp [Cyc7.ofInt, Cyc7.conj]
      have hmf : Cyc7.mul (Cyc7.ofInt (f7Deriv n f h a)) (Cyc7.ofInt (f7Deriv n f h b)) =
                 Cyc7.ofInt (f7Deriv n f h a * f7Deriv n f h b) := by
        simp [Cyc7.ofInt, Cyc7.mul]
      rw [hcf, Cyc7.mul_four_shuffle, hmf, Cyc7.tr_ofInt_mul]
      unfold f7Deriv
      grind
    rw [intFinSum_congr M h1, intFinSum_swap]
    apply intFinSum_congr M; intro a _
    rw [intFinSum_swap]
    apply intFinSum_congr M; intro b _
    rw [Cyc7.conj_conj, Cyc7.tr_ofInt_mul]; unfold W
    rw [c7FinSum_tr, ← intFinSum_mul_left]
    apply intFinSum_congr M; intro h _
    rw [Cyc7.tr_ofInt_mul]
    grind
  have hcs1 := c7_trace_cs_2d (fun a b => Cyc7.ofInt (f a * f b)) (fun a b => Cyc7.conj (W a b)) M M
  dsimp only at hcs1
  rw [← hS_eq] at hcs1
  have hA1 : intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (Cyc7.ofInt (f a * f b))) M) M =
             3 * (L2_f7 n f * L2_f7 n f) := by
    unfold L2_f7
    rw [← intFinSum_mul_right, ← intFinSum_mul_left]
    apply intFinSum_congr M; intro a _
    rw [← intFinSum_mul_left, ← intFinSum_mul_left]
    apply intFinSum_congr M; intro b _
    rw [Cyc7.galoisNorm_ofInt]
    grind
  have hB1 : intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (Cyc7.conj (W a b))) M) M =
             intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (W a b)) M) M := by
    apply intFinSum_congr M; intro a _
    apply intFinSum_congr M; intro b _
    exact Cyc7.galoisNorm_conj _
  rw [hA1, hB1] at hcs1
  let Wsum := intFinSum (fun a => intFinSum (fun b => Cyc7.galoisNorm (W a b)) M) M
  have hstep1 : specSumPhi7 n f phi * specSumPhi7 n f phi <= 3 * (L2_f7 n f * L2_f7 n f) * Wsum := by
    have h4l : (2 * specSumPhi7 n f phi) * (2 * specSumPhi7 n f phi) =
               4 * (specSumPhi7 n f phi * specSumPhi7 n f phi) := by grind
    have h4r : 4 * (3 * (L2_f7 n f * L2_f7 n f)) * Wsum =
               4 * (3 * (L2_f7 n f * L2_f7 n f) * Wsum) := by grind
    change (2 * specSumPhi7 n f phi) * (2 * specSumPhi7 n f phi) <=
           4 * (3 * (L2_f7 n f * L2_f7 n f)) * Wsum at hcs1
    rw [h4l, h4r] at hcs1
    omega
  have hW_group : Wsum =
      intFinSum (fun k => intFinSum (fun r => diffMult7 n phi k r * Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M) M := by
    unfold Wsum
    rw [f7_shift_coupling_W_identity n f phi]
    have hrew : ∀ h1 h2, h1 < M → h2 < M →
        Cyc7.galoisNorm (hat7Int n (f7Deriv n f (f7Sub n h2 h1)) (f7Sub n (phi h1) (phi h2))) =
        intFinSum (fun k => intFinSum (fun r =>
          (if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi h1) (phi h2) = r) then 1 else 0) *
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M) M := by
      intro h1 h2 _ _
      let k0 := f7Sub n h2 h1
      let r0 := f7Sub n (phi h1) (phi h2)
      have hk0 : k0 < M := f7Add_lt n _ _
      have hr0 : r0 < M := f7Add_lt n _ _
      have hk_e : ∀ k, k < M →
          intFinSum (fun r => (if decide (k0 = k) && decide (r0 = r) then 1 else 0) *
            Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M =
          if k = k0 then Cyc7.galoisNorm (hat7Int n (f7Deriv n f k0) r0) else 0 := by
        intro k _
        by_cases hkk : k = k0
        · subst hkk
          simp only [decide_true, Bool.true_and, ite_true]
          have hr_e : ∀ r, r < M →
              (if decide (r0 = r) then (1 : Int) else 0) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f k0) r) =
              if r = r0 then Cyc7.galoisNorm (hat7Int n (f7Deriv n f k0) r) else 0 := by
            intro r _
            by_cases hrr : r = r0
            · subst hrr; simp
            · have hne : r0 ≠ r := fun h => hrr h.symm
              simp [hrr, hne]
          rw [intFinSum_congr M hr_e, intFinSum_indicator (fun r => Cyc7.galoisNorm (hat7Int n (f7Deriv n f k0) r)) r0 M hr0]
        · have hne : k0 ≠ k := fun h => hkk h.symm
          simp [hne, hkk, intFinSum_zero]
      rw [intFinSum_congr M hk_e, intFinSum_indicator (fun _ => Cyc7.galoisNorm (hat7Int n (f7Deriv n f k0) r0)) k0 M hk0]
    rw [intFinSum_congr M (fun h1 hh1 => intFinSum_congr M (fun h2 hh2 => hrew h1 h2 hh1 hh2))]
    have hsw1 : ∀ h1, h1 < M →
        intFinSum (fun h2 => intFinSum (fun k => intFinSum (fun r =>
          (if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi h1) (phi h2) = r) then 1 else 0) *
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M) M) M =
        intFinSum (fun k => intFinSum (fun r => intFinSum (fun h2 =>
          (if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi h1) (phi h2) = r) then 1 else 0) *
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M) M) M := by
      intro h1 _
      rw [intFinSum_swap]
      apply intFinSum_congr M; intro k _
      rw [intFinSum_swap]
    rw [intFinSum_congr M hsw1, intFinSum_swap]
    apply intFinSum_congr M; intro k _
    rw [intFinSum_swap]
    apply intFinSum_congr M; intro r _
    unfold diffMult7
    rw [← intFinSum_mul_right]
    apply intFinSum_congr M; intro h1 _
    rw [← intFinSum_mul_right]
  have hcs2 := int_cs_2d (fun k r => diffMult7 n phi k r) (fun k r => Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M M
  dsimp only at hcs2
  rw [← hW_group] at hcs2
  have hspec_sq_ub :
      intFinSum (fun k => intFinSum (fun r =>
        Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M) M <=
      9 * ((7 ^ n : Int) ^ 3) * (L2_f7 n f * L2_f7 n f) := by
    have hk_ub : ∀ k, k < M →
        intFinSum (fun r =>
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M <=
        9 * ((7 ^ n : Int) * (7 ^ n : Int)) * (L2_f7 n f * L2_f7 n f) := by
      intro k _
      have hL2_dk : L2_f7 n (f7Deriv n f k) <= L2_f7 n f := by
        unfold L2_f7 f7Deriv
        apply intFinSum_mono M; intro x _
        have hsq := int_sq_le_one (hb (f7Add n x k) (f7Add_lt n _ _)).1 (hb (f7Add n x k) (f7Add_lt n _ _)).2
        have hre : (f x * f (f7Add n x k)) * (f x * f (f7Add n x k)) =
                   (f x * f x) * (f (f7Add n x k) * f (f7Add n x k)) := by grind
        rw [hre]
        have hm := Int.mul_le_mul_of_nonneg_left hsq (Cyc7.int_sq_nonneg (f x))
        rw [Int.mul_one] at hm
        exact hm
      have hsum_dk := f7_parseval_int n (f7Deriv n f k)
      have hgn_ub : ∀ r, r < M →
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r) <= 3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f k) := by
        intro r hr
        rw [← hsum_dk]
        have hpt : ∀ gam, gam < M →
            (if gam = r then Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) gam) else 0) <=
            Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) gam) := by
          intro gam _
          by_cases heq : gam = r
          · simp [heq]
          · simp [heq, Cyc7.galoisNorm_nonneg]
        have hs := intFinSum_mono M hpt
        rw [intFinSum_indicator (fun gam => Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) gam)) r M hr] at hs
        exact hs
      have h1 : intFinSum (fun r =>
          Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M <=
          (3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f k)) *
          intFinSum (fun r => Cyc7.galoisNorm (hat7Int n (f7Deriv n f k) r)) M := by
        rw [← intFinSum_mul_left]
        apply intFinSum_mono M; intro r hr
        exact Int.mul_le_mul_of_nonneg_right (hgn_ub r hr) (Cyc7.galoisNorm_nonneg _)
      rw [hsum_dk] at h1
      have hL2_dk_nn : 0 <= L2_f7 n (f7Deriv n f k) := intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
      have hL2_sq := int_sq_le_sq hL2_dk_nn hL2_dk
      have hM2_nn : (0 : Int) <= 9 * ((7 ^ n : Int) * (7 ^ n : Int)) := by
        have hsq := Cyc7.int_sq_nonneg (7 ^ n : Int)
        omega
      have h2 := Int.mul_le_mul_of_nonneg_left hL2_sq hM2_nn
      have hre : (3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f k)) * (3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f k)) =
                 9 * ((7 ^ n : Int) * (7 ^ n : Int)) * (L2_f7 n (f7Deriv n f k) * L2_f7 n (f7Deriv n f k)) := by grind
      rw [hre] at h1
      exact Int.le_trans h1 h2
    have hsum := intFinSum_mono M hk_ub
    rw [intFinSum_const] at hsum
    have hMcast : (M : Int) = (7 ^ n : Int) := natCast_pow7 n
    rw [hMcast] at hsum
    have hre : (7 ^ n : Int) * (9 * ((7 ^ n : Int) * (7 ^ n : Int)) * (L2_f7 n f * L2_f7 n f)) =
               9 * ((7 ^ n : Int) ^ 3) * (L2_f7 n f * L2_f7 n f) := by grind
    rw [hre] at hsum
    exact hsum
  have hE_nn : 0 <= derivGraphEnergy7 n phi :=
    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _))
  have hW2 : Wsum * Wsum <= derivGraphEnergy7 n phi * (9 * ((7 ^ n : Int) ^ 3) * (L2_f7 n f * L2_f7 n f)) :=
    Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_left hspec_sq_ub hE_nn)
  have hS4 := int_sq_le_sq (Cyc7.int_sq_nonneg (specSumPhi7 n f phi)) hstep1
  have hL2_4_nn : 0 <= (3 * (L2_f7 n f * L2_f7 n f)) * (3 * (L2_f7 n f * L2_f7 n f)) := Cyc7.int_sq_nonneg _
  have hre1 : (3 * (L2_f7 n f * L2_f7 n f) * Wsum) * (3 * (L2_f7 n f * L2_f7 n f) * Wsum) =
              ((3 * (L2_f7 n f * L2_f7 n f)) * (3 * (L2_f7 n f * L2_f7 n f))) * (Wsum * Wsum) := by grind
  rw [hre1] at hS4
  have hcomb := Int.le_trans hS4 (Int.mul_le_mul_of_nonneg_left hW2 hL2_4_nn)
  have hpow4 : (specSumPhi7 n f phi) ^ 4 =
               (specSumPhi7 n f phi * specSumPhi7 n f phi) * (specSumPhi7 n f phi * specSumPhi7 n f phi) := by grind
  have hre2 : (3 * (L2_f7 n f * L2_f7 n f)) * (3 * (L2_f7 n f * L2_f7 n f)) *
              (derivGraphEnergy7 n phi * (9 * (7 ^ n : Int) ^ 3 * (L2_f7 n f * L2_f7 n f))) =
              81 * (7 ^ n : Int) ^ 3 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi := by grind
  rw [hpow4, ← hre2]
  exact hcomb

/-- Helper: argmax selector on `{0..M-1}` (`M > 0`). -/
def argmaxInt (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => let prev := argmaxInt g (k + 1); if g prev <= g (k + 1) then k + 1 else prev

theorem argmaxInt_lt (g : Nat → Int) : ∀ M, 0 < M → argmaxInt g M < M
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp [argmaxInt]
  | k + 2, _ => by
    simp only [argmaxInt]
    split
    · omega
    · have ih := argmaxInt_lt g (k + 1) (by omega)
      omega

theorem argmaxInt_ge (g : Nat → Int) : ∀ M i, i < M → g i <= g (argmaxInt g M)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp [argmaxInt]
  | k + 2, i, hi => by
    simp only [argmaxInt]
    by_cases hcmp : g (argmaxInt g (k + 1)) <= g (k + 1)
    · simp only [hcmp, ite_true]
      by_cases heq : i = k + 1
      · subst heq; exact Int.le_refl _
      · exact Int.le_trans (argmaxInt_ge g (k + 1) i (by omega)) hcmp
    · simp only [hcmp, ite_false]
      by_cases heq : i = k + 1
      · subst heq; omega
      · exact argmaxInt_ge g (k + 1) i (by omega)

/-- **MAIN M04 THEOREM 2 (EXACT `F_7^n` `U^3` => 2D DERIVATIVE-GRAPH ADDITIVE ENERGY)**:
    For EVERY `n : Nat` and EVERY `f : Nat → Int` with `-1 <= f x <= 1`, the greedy max-frequency
    selector `phi h = argmax_{r < 7^n} galoisNorm (hat7Int (d_h f) r)` satisfies:
      `(U3_f7 n f) ^ 4 <= 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi`. -/
theorem f7_u3_to_deriv_graph_energy (n : Nat) (f : Nat → Int)
    (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) :
    ∃ phi : Nat → Nat, (∀ h, phi h < 7 ^ n) ∧
      (U3_f7 n f) ^ 4 <= 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi := by
  let M := 7 ^ n
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  let phi : Nat → Nat := fun h => argmaxInt (fun r => Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) r)) M
  refine ⟨phi, fun _ => argmaxInt_lt _ M hM_pos, ?_⟩
  have hU3_le : U3_f7 n f <= (7 ^ n : Int) * specSumPhi7 n f phi := by
    unfold U3_f7 specSumPhi7
    rw [← intFinSum_mul_left]
    apply intFinSum_mono M; intro h _
    have hL2_dh : L2_f7 n (f7Deriv n f h) <= (7 ^ n : Int) := by
      unfold L2_f7 f7Deriv
      have hpt : ∀ x, x < M → (f x * f (f7Add n x h)) * (f x * f (f7Add n x h)) <= 1 := by
        intro x hx
        have s1 := int_sq_le_one (hb x hx).1 (hb x hx).2
        have s2 := int_sq_le_one (hb (f7Add n x h) (f7Add_lt n _ _)).1 (hb (f7Add n x h) (f7Add_lt n _ _)).2
        have hre : (f x * f (f7Add n x h)) * (f x * f (f7Add n x h)) =
                   (f x * f x) * (f (f7Add n x h) * f (f7Add n x h)) := by grind
        rw [hre]
        have hm := Int.mul_le_mul s1 s2 (Cyc7.int_sq_nonneg _) (by omega)
        omega
      have hs := intFinSum_mono M hpt
      rw [intFinSum_const] at hs
      have hMcast : (M : Int) = (7 ^ n : Int) := natCast_pow7 n
      rw [hMcast] at hs
      dsimp only [M] at hs
      omega
    have h1 : 3 * (7 ^ n : Int) * U2_f7 n (f7Deriv n f h) <=
              Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h)) * (3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f h)) := by
      rw [← f7_u2_eq_l4_int n (f7Deriv n f h), ← f7_parseval_int n (f7Deriv n f h), ← intFinSum_mul_left]
      apply intFinSum_mono M; intro r hr
      have hsq := Cyc7.galoisNorm_mul_self_le (hat7Int n (f7Deriv n f h) r)
      have hmx := argmaxInt_ge (fun r => Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) r)) M r hr
      exact Int.le_trans hsq (Int.mul_le_mul_of_nonneg_right hmx (Cyc7.galoisNorm_nonneg _))
    have h7_pos : (0 : Int) < (7 ^ n : Int) := by
      rw [← natCast_pow7 n]
      exact Int.natCast_pos.mpr hM_pos
    have h2 : Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h)) * (3 * (7 ^ n : Int) * L2_f7 n (f7Deriv n f h)) <=
              (3 * (7 ^ n : Int)) * ((7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))) := by
      have hm := Int.mul_le_mul_of_nonneg_left hL2_dh (by omega : (0 : Int) <= 3 * (7 ^ n : Int))
      have hm2 := Int.mul_le_mul_of_nonneg_left hm (Cyc7.galoisNorm_nonneg (hat7Int n (f7Deriv n f h) (phi h)))
      have hre : Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h)) * (3 * (7 ^ n : Int) * (7 ^ n : Int)) =
                 (3 * (7 ^ n : Int)) * ((7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))) := by grind
      rw [hre] at hm2
      exact hm2
    have hcomb := Int.le_trans h1 h2
    have h3M_pos : (0 : Int) < 3 * (7 ^ n : Int) := by omega
    by_cases hle : U2_f7 n (f7Deriv n f h) <= (7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))
    · exact hle
    · exfalso
      have hdiff_pos : 0 < U2_f7 n (f7Deriv n f h) - (7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h)) := by omega
      have hprod_pos := Int.mul_pos h3M_pos hdiff_pos
      have hdist : (3 * (7 ^ n : Int)) * (U2_f7 n (f7Deriv n f h) - (7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))) =
                   3 * (7 ^ n : Int) * U2_f7 n (f7Deriv n f h) -
                   (3 * (7 ^ n : Int)) * ((7 ^ n : Int) * Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (phi h))) := by grind
      omega
  have hU3_nn : 0 <= U3_f7 n f :=
    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _))
  have hU3_2 := int_sq_le_sq hU3_nn hU3_le
  have hU3_4 := int_sq_le_sq (Cyc7.int_sq_nonneg (U3_f7 n f)) hU3_2
  have hre : (((7 ^ n : Int) * specSumPhi7 n f phi) * ((7 ^ n : Int) * specSumPhi7 n f phi)) *
             (((7 ^ n : Int) * specSumPhi7 n f phi) * ((7 ^ n : Int) * specSumPhi7 n f phi)) =
             (7 ^ n : Int) ^ 4 * (specSumPhi7 n f phi) ^ 4 := by grind
  have hpow4 : (U3_f7 n f) ^ 4 = (U3_f7 n f * U3_f7 n f) * (U3_f7 n f * U3_f7 n f) := by grind
  rw [← hpow4, hre] at hU3_4
  have hM4_nn : (0 : Int) <= (7 ^ n : Int) ^ 4 := by
    have hsq : (7 ^ n : Int) ^ 4 = ((7 ^ n : Int) * (7 ^ n : Int)) * ((7 ^ n : Int) * (7 ^ n : Int)) := by grind
    rw [hsq]
    exact Cyc7.int_sq_nonneg _
  have hfin := Int.le_trans hU3_4 (Int.mul_le_mul_of_nonneg_left (f7_shift_coupling_energy n f phi hb) hM4_nn)
  have hre2 : (7 ^ n : Int) ^ 4 * (81 * (7 ^ n : Int) ^ 3 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi) =
              81 * (7 ^ n : Int) ^ 7 * (L2_f7 n f) ^ 6 * derivGraphEnergy7 n phi := by grind
  rw [hre2] at hfin
  exact hfin

/-! ### Part 4: Supplementary All-Dimension Sharpness & Non-Vacuity Witnesses -/

private theorem f7Dot_zero_left : ∀ n x, f7Dot n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Dot, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add]
    rw [f7Dot_zero_left n (x / 7)]

private theorem f7Sub_zero_zero : ∀ n, f7Sub n 0 0 = 0
  | 0 => rfl
  | n + 1 => by
    unfold f7Sub
    exact f7Add_neg_self (n + 1) 0

/-- **UNIVERSAL CONSTANT-81 SHARPNESS & NON-VACUITY OF `f7_shift_coupling_energy`**:
    For every dimension `n : Nat`, the constant function `f ≡ 1` and zero selector `phi ≡ 0`
    satisfy the boundedness premise `-1 <= f x <= 1` and attain exact equality `81 * (7^n)^12`
    in `f7_shift_coupling_energy`. -/
theorem f7_shift_coupling_energy_sharp (n : Nat) :
    let f1 : Nat → Int := fun _ => 1
    let phi0 : Nat → Nat := fun _ => 0
    (∀ x, x < 7 ^ n → -1 <= f1 x ∧ f1 x <= 1) ∧
    L2_f7 n f1 = (7 ^ n : Int) ∧
    specSumPhi7 n f1 phi0 = 3 * (7 ^ n : Int) ^ 3 ∧
    derivGraphEnergy7 n phi0 = (7 ^ n : Int) ^ 3 ∧
    (specSumPhi7 n f1 phi0) ^ 4 =
      81 * (7 ^ n : Int) ^ 3 * (L2_f7 n f1) ^ 6 * derivGraphEnergy7 n phi0 := by
  dsimp only
  let M := 7 ^ n
  let f1 : Nat → Int := fun _ => 1
  let phi0 : Nat → Nat := fun _ => 0
  have hhb : ∀ x, x < M → -1 <= f1 x ∧ f1 x <= 1 := fun _ _ => by simp [f1]
  have hL2 : L2_f7 n f1 = (7 ^ n : Int) := by
    unfold L2_f7
    simp only [f1, Int.mul_one]
    rw [intFinSum_const, natCast_pow7 n, Int.mul_one]
  have hspec : specSumPhi7 n f1 phi0 = 3 * (7 ^ n : Int) ^ 3 := by
    unfold specSumPhi7
    have hterm : ∀ h, h < M →
        Cyc7.galoisNorm (hat7Int n (f7Deriv n f1 h) (phi0 h)) = 3 * ((7 ^ n : Int) * (7 ^ n : Int)) := by
      intro h _
      have hhat : hat7Int n (f7Deriv n f1 h) (phi0 h) = Cyc7.ofInt (7 ^ n : Int) := by
        unfold hat7Int f7Deriv chi7
        have hc : ∀ x, x < M →
            Cyc7.mul (Cyc7.ofInt (f1 x * f1 (f7Add n x h))) (Cyc7.zetaPow (f7Dot n (phi0 h) x)) =
            Cyc7.ofInt 1 := by
          intro x _
          simp only [f1, phi0, Int.mul_one, f7Dot_zero_left]
          rfl
        rw [c7FinSum_congr M hc, c7FinSum_ofInt, intFinSum_const, natCast_pow7 n, Int.mul_one]
      rw [hhat, Cyc7.galoisNorm_ofInt]
    rw [intFinSum_congr M hterm, intFinSum_const, natCast_pow7 n]
    grind
  have henergy : derivGraphEnergy7 n phi0 = (7 ^ n : Int) ^ 3 := by
    unfold derivGraphEnergy7
    have hdm : ∀ k, k < M → ∀ r, r < M →
        diffMult7 n phi0 k r = if r = 0 then (7 ^ n : Int) else 0 := by
      intro k hk r _
      unfold diffMult7
      by_cases hr0 : r = 0
      · subst hr0
        simp only [ite_true]
        have hh1 : ∀ h1, h1 < M →
            intFinSum (fun h2 =>
              if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi0 h1) (phi0 h2) = 0) then (1 : Int) else 0) M = 1 := by
          intro h1 hh1
          have htarget : f7Add n h1 k < M := f7Add_lt n h1 k
          have hsub_iff : ∀ h2, h2 < M → (f7Sub n h2 h1 = k ↔ h2 = f7Add n h1 k) := by
            intro h2 hh2
            constructor
            · intro heq
              have h1' := f7Add_sub_cancel n h2 h1 hh2
              rw [heq] at h1'
              exact h1'.symm
            · intro heq
              subst heq
              have hc := f7Sub_add_cancel_right n k 0 h1 hk (Nat.pow_pos (by omega))
              rw [f7Add_comm n k h1, f7Add_comm n 0 h1, f7Add_zero_right n h1 hh1] at hc
              rw [hc]
              unfold f7Sub
              have hneg0 : f7Neg n 0 = 0 := by
                have hz := f7Add_neg_self n 0
                rw [f7Add_comm, f7Add_zero_right n (f7Neg n 0) (f7Neg_lt n 0)] at hz
                exact hz
              rw [hneg0, f7Add_zero_right n k hk]
          have hinner : ∀ h2, h2 < M →
              (if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi0 h1) (phi0 h2) = 0) then (1 : Int) else 0) =
              if h2 = f7Add n h1 k then (1 : Int) else 0 := by
            intro h2 hh2
            simp only [phi0, f7Sub_zero_zero, decide_true, Bool.and_true]
            by_cases heq : h2 = f7Add n h1 k
            · have hs : f7Sub n h2 h1 = k := (hsub_iff h2 hh2).mpr heq
              rw [heq] at hs
              simp [heq, hs]
            · have hns : f7Sub n h2 h1 ≠ k := fun hs => heq ((hsub_iff h2 hh2).mp hs)
              simp [heq, hns]
          rw [intFinSum_congr M hinner, intFinSum_indicator (fun _ => (1 : Int)) (f7Add n h1 k) M htarget]
        rw [intFinSum_congr M hh1, intFinSum_const, natCast_pow7 n, Int.mul_one]
      · simp only [hr0, ite_false]
        have hzero : ∀ h1, h1 < M →
            intFinSum (fun h2 =>
              if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi0 h1) (phi0 h2) = r) then (1 : Int) else 0) M = 0 := by
          intro h1 _
          have h0' : ∀ h2, h2 < M →
              (if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi0 h1) (phi0 h2) = r) then (1 : Int) else 0) = 0 := by
            intro h2 _
            have hne : (0 : Nat) ≠ r := fun h => hr0 h.symm
            simp [phi0, f7Sub_zero_zero, hne]
          rw [intFinSum_congr M h0', intFinSum_zero]
        rw [intFinSum_congr M hzero, intFinSum_zero]
    have hk_e : ∀ k, k < M →
        intFinSum (fun r => diffMult7 n phi0 k r * diffMult7 n phi0 k r) M = (7 ^ n : Int) * (7 ^ n : Int) := by
      intro k hk
      have hr_e : ∀ r, r < M →
          diffMult7 n phi0 k r * diffMult7 n phi0 k r =
          if r = 0 then (7 ^ n : Int) * (7 ^ n : Int) else 0 := by
        intro r hr
        rw [hdm k hk r hr]
        by_cases hr0 : r = 0
        · simp [hr0]
        · simp [hr0]
      rw [intFinSum_congr M hr_e,
          intFinSum_indicator (fun _ => (7 ^ n : Int) * (7 ^ n : Int)) 0 M (Nat.pow_pos (by omega))]
    rw [intFinSum_congr M hk_e, intFinSum_const, natCast_pow7 n]
    grind
  refine ⟨hhb, hL2, hspec, henergy, ?_⟩
  rw [hL2, hspec, henergy]
  grind

/-- **NON-VACUITY OF `f7_u3_to_deriv_graph_energy`**:
    For every dimension `n : Nat`, `f ≡ 1` satisfies the boundedness hypothesis and has
    strictly positive Gowers `U^3` energy `U3_f7 n (fun _ => 1) = (7^n)^4 > 0`. -/
theorem nonvacuity_f7_u3_energy (n : Nat) :
    let f1 : Nat → Int := fun _ => 1
    (∀ x, x < 7 ^ n → -1 <= f1 x ∧ f1 x <= 1) ∧
    U3_f7 n f1 = (7 ^ n : Int) ^ 4 ∧
    0 < U3_f7 n f1 := by
  dsimp only
  let M := 7 ^ n
  let f1 : Nat → Int := fun _ => 1
  have hhb : ∀ x, x < M → -1 <= f1 x ∧ f1 x <= 1 := fun _ _ => by simp [f1]
  have hU3 : U3_f7 n f1 = (7 ^ n : Int) ^ 4 := by
    unfold U3_f7 U2_f7 U1_f7 f7Deriv
    have h1 : ∀ h1, h1 < M →
        intFinSum (fun h2 =>
          intFinSum (fun x => f1 x * f1 (f7Add n x h1) * (f1 (f7Add n x h2) * f1 (f7Add n (f7Add n x h2) h1))) M *
          intFinSum (fun x => f1 x * f1 (f7Add n x h1) * (f1 (f7Add n x h2) * f1 (f7Add n (f7Add n x h2) h1))) M) M =
        (7 ^ n : Int) ^ 3 := by
      intro h1 _
      have h2 : ∀ h2, h2 < M →
          intFinSum (fun x => f1 x * f1 (f7Add n x h1) * (f1 (f7Add n x h2) * f1 (f7Add n (f7Add n x h2) h1))) M *
          intFinSum (fun x => f1 x * f1 (f7Add n x h1) * (f1 (f7Add n x h2) * f1 (f7Add n (f7Add n x h2) h1))) M =
          (7 ^ n : Int) * (7 ^ n : Int) := by
        intro h2 _
        simp only [f1, Int.mul_one]
        rw [intFinSum_const, natCast_pow7 n, Int.mul_one]
      rw [intFinSum_congr M h2, intFinSum_const, natCast_pow7 n]
      grind
    rw [intFinSum_congr M h1, intFinSum_const, natCast_pow7 n]
    grind
  have hpos : (0 : Int) < (7 ^ n : Int) ^ 4 := by
    have h7pos : (0 : Int) < (7 ^ n : Int) := by
      rw [← natCast_pow7 n]
      exact Int.natCast_pos.mpr (Nat.pow_pos (by omega))
    have h2pos : (0 : Int) < (7 ^ n : Int) * (7 ^ n : Int) := Int.mul_pos h7pos h7pos
    have h4pos : (0 : Int) < ((7 ^ n : Int) * (7 ^ n : Int)) * ((7 ^ n : Int) * (7 ^ n : Int)) :=
      Int.mul_pos h2pos h2pos
    have hre : (7 ^ n : Int) ^ 4 = ((7 ^ n : Int) * (7 ^ n : Int)) * ((7 ^ n : Int) * (7 ^ n : Int)) := by grind
    omega
  exact ⟨hhb, hU3, by rw [hU3]; exact hpos⟩

end Erdos142.F7ShiftCoupling
