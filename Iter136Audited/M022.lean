set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M022 — Exact 5th Cyclotomic Ring `Z[ζ_5]` & Finite Fourier Analysis on `F_5^n`

- **Original atlas filename:** `F5_Cyclotomic_Zeta5_Core.lean`
- **Namespace:** `Erdos142.Cyc5Harmonic`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract had no mathematical defects
in any of its 55 theorem statements, but failed Lean 4.36.0 Core compilation due to
minor proof-tactic issues (`conj_conj` closing early under `simp`, `c5FinSum_swap` base
case rewrite mismatch, single-line `;` tactic scoping in `c5FinSum_indicator` and
`chi5_sum_single`, `omega` applied to nonlinear mod-5 products in `f5Dot_add_right` and
`f5Dot_neg_right`, an unsimplified `r % 5` case in `c5FinSum_f5Add_eq`, rewrite order in
`f5_orthogonality`, `f5_plancherel`, and `f5_conv_hat`, and over-eager unfolding of
`Cyc5.ofInt`/`Cyc5.mul` inside `f5_parseval_galoisNorm`). All 55 original theorems are
proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core, together
with three supplementary normalization and positive-definiteness checks for `galoisNorm`
(`Cyc5.galoisNorm_eq_zero_iff`, `Cyc5.galoisNorm_ofInt`, `Cyc5.galoisNorm_zetaPow`).

**Exact formal boundary:** This module unconditionally machine-checks, for all `n : Nat`
and arbitrary functions `f g : Nat → Cyc5` (or `Nat → Int`), (1) exact ring and
complex-conjugation laws in the 5th cyclotomic integer ring `Z[ζ_5]` together with
non-negativity and positive-definiteness of the Galois-trace squared modulus
`galoisNorm u = |u(ζ)|^2 + |u(ζ^2)|^2 = 2*(u*conj u).a0 - (u*conj u).a2`; (2) exact
base-5 vector-space operations, additive translation invariance, and character
orthogonality on `F_5^n`; and (3) exact Fourier inversion (`f5_inversion`), Plancherel
(`f5_plancherel`), Galois-trace Parseval (`f5_parseval_galoisNorm`), and the additive
convolution theorem (`f5_conv_hat`) on `F_5^n`. These are classical finite harmonic
analysis foundations and do not by themselves yield progression-counting bounds or any
resolution of Erdős Problem #142.
-/

namespace Erdos142.Cyc5Harmonic

/-! ### Part 1: Exact 5th Cyclotomic Integer Ring `Z[ζ_5]` (`ζ^4 + ζ^3 + ζ^2 + ζ + 1 = 0`) -/

/-- Exact element `a0 + a1*ζ + a2*ζ^2 + a3*ζ^3 ∈ Z[ζ_5]`. -/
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

def add (u v : Cyc5) : Cyc5 :=
  ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3⟩

/-- Exact multiplication in `Z[ζ_5]` reducing `ζ^4 = -1-ζ-ζ^2-ζ^3`, `ζ^5 = 1`, `ζ^6 = ζ`. -/
def mul (u v : Cyc5) : Cyc5 :=
  let c0 := u.a0 * v.a0
  let c1 := u.a0 * v.a1 + u.a1 * v.a0
  let c2 := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3 := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4 := u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1
  let c5 := u.a2 * v.a3 + u.a3 * v.a2
  let c6 := u.a3 * v.a3
  ⟨c0 + c5 - c4, c1 + c6 - c4, c2 - c4, c3 - c4⟩

/-- Exact complex conjugation `ζ ↦ ζ^4 = -1 - ζ - ζ^2 - ζ^3`. -/
def conj (u : Cyc5) : Cyc5 :=
  ⟨u.a0 - u.a1, -u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

/-- Exact Galois-averaged squared modulus `|u(ζ)|^2 + |u(ζ^2)|^2 = 2*(u*conj u).a0 - (u*conj u).a2`. -/
def galoisNorm (u : Cyc5) : Int :=
  let p := mul u (conj u)
  2 * p.a0 - p.a2

theorem add_zero (u : Cyc5) : add u zero = u := by cases u; simp [add, zero]

theorem zero_add (u : Cyc5) : add zero u = u := by cases u; simp [add, zero]

theorem add_comm (u v : Cyc5) : add u v = add v u := by
  cases u; cases v; simp [add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem add_assoc (u v w : Cyc5) : add (add u v) w = add u (add v w) := by
  cases u; cases v; cases w; simp [add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_zero (u : Cyc5) : mul u zero = zero := by cases u; simp [mul, zero]

theorem zero_mul (u : Cyc5) : mul zero u = zero := by cases u; simp [mul, zero]

theorem mul_one (u : Cyc5) : mul u one = u := by cases u; simp [mul, one]

theorem one_mul (u : Cyc5) : mul one u = u := by cases u; simp [mul, one]

theorem mul_comm (u v : Cyc5) : mul u v = mul v u := by
  cases u; cases v; simp [mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc5) : mul (mul u v) w = mul u (mul v w) := by
  cases u; cases v; cases w; simp [mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc5) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc5) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc5) : conj (add u v) = add (conj u) (conj v) := by
  cases u; cases v; simp [conj, add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc5) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc5) : conj (conj u) = u := by
  cases u; simp [conj]

/-- Exact real structure of `u * conj u` in `Z[ζ_5]`: `(R0, 0, R2, R2)`. -/
theorem mul_conj_real (u : Cyc5) :
    (mul u (conj u)).a1 = 0 ∧ (mul u (conj u)).a2 = (mul u (conj u)).a3 := by
  cases u; simp [mul, conj]; constructor <;> grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

private theorem galoisNorm_twice_sos (a0 a1 a2 a3 : Int) :
    2 * galoisNorm ⟨a0, a1, a2, a3⟩ =
      (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
      (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) +
      a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 := by
  unfold galoisNorm mul conj
  dsimp only
  grind

/-- Exact Non-Negativity of `galoisNorm u = |u(ζ)|^2 + |u(ζ^2)|^2 >= 0` via 10-square SOS identity! -/
theorem galoisNorm_nonneg (u : Cyc5) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 =>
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
    have hid := galoisNorm_twice_sos a0 a1 a2 a3
    omega

/-- Supplementary positive-definiteness check: `galoisNorm u = 0 ↔ u = zero`. -/
theorem galoisNorm_eq_zero_iff (u : Cyc5) : galoisNorm u = 0 ↔ u = zero := by
  cases u with
  | mk a0 a1 a2 a3 =>
    constructor
    · intro h0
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
      have hid := galoisNorm_twice_sos a0 a1 a2 a3
      have ha0 : a0 * a0 = 0 := by omega
      have ha1 : a1 * a1 = 0 := by omega
      have ha2 : a2 * a2 = 0 := by omega
      have ha3 : a3 * a3 = 0 := by omega
      have z0 : a0 = 0 := by rcases Int.mul_eq_zero.mp ha0 with h | h <;> exact h
      have z1' : a1 = 0 := by rcases Int.mul_eq_zero.mp ha1 with h | h <;> exact h
      have z2' : a2 = 0 := by rcases Int.mul_eq_zero.mp ha2 with h | h <;> exact h
      have z3' : a3 = 0 := by rcases Int.mul_eq_zero.mp ha3 with h | h <;> exact h
      simp [zero, z0, z1', z2', z3']
    · intro hz
      rw [hz]
      decide

/-- Supplementary normalization check on integer constants: `galoisNorm (ofInt c) = 2 * c^2`. -/
theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 2 * (c * c) := by
  simp [galoisNorm, ofInt, mul, conj]

/-- Power `ζ_5 ^ (r % 5)`. -/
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
  have h1 : r1 % 5 < 5 := Nat.mod_lt r1 (by omega)
  have h2 : r2 % 5 < 5 := Nat.mod_lt r2 (by omega)
  have hf := zetaPow_add_fin ⟨r1 % 5, h1⟩ ⟨r2 % 5, h2⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 5, conj (zetaPow r.val) = zetaPow (5 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (4 * r) := by
  have hr : r % 5 < 5 := Nat.mod_lt r (by omega)
  have h1 := zetaPow_conj_fin ⟨r % 5, hr⟩
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (4 * r), ← zetaPow_mod (5 - r % 5)]
  have hm : (5 - r % 5) % 5 = (4 * r) % 5 := by omega
  rw [hm]

/-- Supplementary unit-modulus normalization check: `galoisNorm (zetaPow r) = 2`. -/
theorem galoisNorm_zetaPow (r : Nat) : galoisNorm (zetaPow r) = 2 := by
  have hfin : ∀ k : Fin 5, galoisNorm (zetaPow k.val) = 2 := by decide
  rw [← zetaPow_mod r]
  exact hfin ⟨r % 5, Nat.mod_lt r (by omega)⟩

private theorem mul_mul_mul_comm (a b c d : Cyc5) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc a b (mul c d), ← mul_assoc b c d, mul_comm b c,
      mul_assoc c b d, ← mul_assoc a c (mul b d)]

end Cyc5

/-! ### Part 2: Finite Sums over `Cyc5`, Base-5 Vector Space `F_5^n` & Exact Orthogonality -/

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem c5FinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_zero : ∀ k, c5FinSum (fun _ => Cyc5.zero) k = Cyc5.zero
  | 0 => rfl
  | k + 1 => by simp [c5FinSum, c5FinSum_zero k, Cyc5.add_zero]

theorem c5FinSum_add (f g : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.add (f i) (g i)) k = Cyc5.add (c5FinSum f k) (c5FinSum g k)
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_add f g k]
    cases c5FinSum f k; cases c5FinSum g k; cases f k; cases g k
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul c (f i)) k = Cyc5.mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, Cyc5.mul_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_left c f k, Cyc5.mul_add]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul (f i) c) k = Cyc5.mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, Cyc5.zero_mul]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_right c f k, Cyc5.add_mul]

theorem c5FinSum_conj (f : Nat → Cyc5) :
    ∀ k, Cyc5.conj (c5FinSum f k) = c5FinSum (fun i => Cyc5.conj (f i)) k
  | 0 => by simp [c5FinSum, Cyc5.conj, Cyc5.zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [Cyc5.conj_add, c5FinSum_conj f k]

theorem c5FinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, c5FinSum (fun i => c5FinSum (fun j => F i j) k) m =
           c5FinSum (fun j => c5FinSum (fun i => F i j) m) k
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
    ∀ m, c5FinSum f (5 * m) =
         c5FinSum (fun r => c5FinSum (fun q => f (r + 5 * q)) m) 5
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
    cases f (5 * m); cases f (5 * m + 1); cases f (5 * m + 2); cases f (5 * m + 3); cases f (5 * m + 4)
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Base-5 vector space `F_5^n`: addition, negation, dot product, and character `chi5`. -/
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
    have ih := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    simp only [f5Neg, Nat.pow_succ]
    have ih := f5Neg_lt n (x / 5)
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

theorem f5Sub_eq_zero_iff (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    f5Sub n a b = 0 ↔ a = b := by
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

private theorem mod5_dot_add (u v w d1 d2 : Nat) :
    (u * ((v + w) % 5) + (d1 + d2) % 5) % 5 =
    ((u * v + d1) % 5 + (u * w + d2) % 5) % 5 := by
  have h1 : (u * ((v + w) % 5) + (d1 + d2) % 5) % 5 = (u * (v + w) + (d1 + d2)) % 5 := by
    rw [Nat.add_mod, Nat.mul_mod u ((v + w) % 5), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((u * v + d1) % 5 + (u * w + d2) % 5) % 5 = ((u * v + d1) + (u * w + d2)) % 5 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have h3 : u * (v + w) + (d1 + d2) = (u * v + d1) + (u * w + d2) := by grind
  rw [h1, h2, h3]

private theorem mod5_dot_neg (u v d : Nat) (hv : v < 5) :
    (u * ((5 - v) % 5) + (4 * d) % 5) % 5 = (4 * ((u * v + d) % 5)) % 5 := by
  have h5v : (5 - v) % 5 = (4 * v) % 5 := by omega
  rw [h5v]
  have h1 : (u * ((4 * v) % 5) + (4 * d) % 5) % 5 = (u * (4 * v) + 4 * d) % 5 := by
    rw [Nat.add_mod, Nat.mul_mod u ((4 * v) % 5), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mod_mod, ← Nat.add_mod]
  have h2 : (4 * ((u * v + d) % 5)) % 5 = (4 * (u * v + d)) % 5 := by
    rw [Nat.mul_mod 4 ((u * v + d) % 5), Nat.mod_mod, ← Nat.mul_mod]
  have h3 : u * (4 * v) + 4 * d = 4 * (u * v + d) := by grind
  rw [h1, h2, h3]

theorem f5Dot_add_right : ∀ n a x y, f5Dot n a (f5Add n x y) = (f5Dot n a x + f5Dot n a y) % 5
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f5Add, f5Dot]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    rw [hm, hd, f5Dot_add_right n (a / 5) (x / 5) (y / 5)]
    exact mod5_dot_add (a % 5) (x % 5) (y % 5) (f5Dot n (a / 5) (x / 5)) (f5Dot n (a / 5) (y / 5))

theorem f5Dot_neg_right : ∀ n a x, f5Dot n a (f5Neg n x) = (4 * f5Dot n a x) % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Neg, f5Dot]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Dot_neg_right n (a / 5) (x / 5)]
    exact mod5_dot_neg (a % 5) (x % 5) (f5Dot n (a / 5) (x / 5)) (Nat.mod_lt x (by omega))

theorem chi5_comm (n a x : Nat) : chi5 n a x = chi5 n x a := by
  unfold chi5
  rw [f5Dot_comm]

theorem chi5_add_right (n a x y : Nat) :
    chi5 n a (f5Add n x y) = Cyc5.mul (chi5 n a x) (chi5 n a y) := by
  unfold chi5
  rw [f5Dot_add_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]

theorem chi5_conj (n a x : Nat) : Cyc5.conj (chi5 n a x) = chi5 n a (f5Neg n x) := by
  unfold chi5
  rw [f5Dot_neg_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_conj]

theorem chi5_sub_left (n a b x : Nat) :
    chi5 n (f5Sub n a b) x = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) := by
  rw [chi5_comm, chi5_comm n a x, chi5_comm n b x, f5Sub, chi5_add_right, chi5_conj]

/-- Exact base-5 translation invariance `x ↦ f5Add n x t` on `{0..5^n - 1}`! -/
theorem c5FinSum_f5Add_eq :
    ∀ n (f : Nat → Cyc5) (t : Nat),
      c5FinSum (fun x => f (f5Add n x t)) (5 ^ n) = c5FinSum f (5 ^ n)
  | 0, f, t => by simp [c5FinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, c5FinSum_base5_split, c5FinSum_base5_split]
    have hinner : ∀ r, r < 5 →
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
    rw [c5FinSum_congr 5 hinner]
    let S : Nat → Cyc5 := fun r => c5FinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change c5FinSum (fun r => S ((r + t % 5) % 5)) 5 = c5FinSum S 5
    match ht with
    | Or.inl h0 =>
      rw [h0]
      exact c5FinSum_congr 5 (fun r hr => by
        have hrm : (r + 0) % 5 = r := by omega
        rw [hrm])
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

/-- Single-character orthogonality on `F_5^n`: `∑_{x < 5^n} chi5 n c x = if c = 0 then 5^n else 0`. -/
theorem chi5_sum_single_1d :
    ∀ d : Fin 5, c5FinSum (fun r => Cyc5.zetaPow (d.val * r)) 5 =
      if d.val = 0 then Cyc5.ofInt 5 else Cyc5.zero := by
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
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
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
        subst hc0
        simp only [Nat.zero_mod, Nat.zero_div, ite_true, Cyc5.ofInt, Cyc5.mul]
        have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc5.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc5.zero_mul]

/-- **EXACT CHARACTER ORTHOGONALITY ON `F_5^n`**:
    `∑_{x < 5^n} chi5 n a x * conj (chi5 n b x) = if a = b then ⟨5^n, 0, 0, 0⟩ else 0`. -/
theorem f5_orthogonality (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    c5FinSum (fun x => Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x))) (5 ^ n) =
      if a = b then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
  have hc : ∀ x, x < 5 ^ n → Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) = chi5 n (f5Sub n a b) x :=
    fun x _ => (chi5_sub_left n a b x).symm
  rw [c5FinSum_congr (5 ^ n) hc, chi5_sum_single n (f5Sub n a b) (f5Add_lt n _ _)]
  by_cases hab : a = b
  · have h0 := (f5Sub_eq_zero_iff n a b ha hb).mpr hab
    rw [h0]
    simp [hab]
  · have hnz : f5Sub n a b ≠ 0 := fun h0 => hab ((f5Sub_eq_zero_iff n a b ha hb).mp h0)
    simp [hab, hnz]

/-! ### Part 3: Fourier Inversion, Plancherel, Galois-Trace Parseval & Convolution on `F_5^n` -/

def hat5 (n : Nat) (f : Nat → Cyc5) (gam : Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.mul (f x) (chi5 n gam x)) (5 ^ n)

def f5Conv (n : Nat) (f g : Nat → Cyc5) (z : Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.mul (f x) (g (f5Sub n z x))) (5 ^ n)

/-- **THEOREM 1 (EXACT FOURIER INVERSION ON `F_5^n`)**:
    `∑_{γ < 5^n} hat5 n f γ * conj (chi5 n γ x) = ofInt (5^n) * f x`. -/
theorem f5_inversion (n x : Nat) (f : Nat → Cyc5) (hx : x < 5 ^ n) :
    c5FinSum (fun gam => Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f x) := by
  unfold hat5
  have h1 : ∀ gam, gam < 5 ^ n →
      Cyc5.mul (c5FinSum (fun y => Cyc5.mul (f y) (chi5 n gam y)) (5 ^ n)) (Cyc5.conj (chi5 n gam x)) =
      c5FinSum (fun y => Cyc5.mul (f y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) := by
    intro gam _
    rw [← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro y _
    rw [chi5_comm n gam y, chi5_comm n gam x, Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ y, y < 5 ^ n →
      c5FinSum (fun gam => Cyc5.mul (f y) (Cyc5.mul (chi5 n y gam) (Cyc5.conj (chi5 n x gam)))) (5 ^ n) =
      if y = x then Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f y) else Cyc5.zero := by
    intro y hy
    rw [c5FinSum_mul_left, f5_orthogonality n y x hy hx]
    split
    · exact Cyc5.mul_comm _ _
    · exact Cyc5.mul_zero _
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_indicator (fun y => Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f y)) x (5 ^ n) hx]

/-- **THEOREM 2 (EXACT PLANCHEREL IDENTITY ON `F_5^n`)**:
    `∑_{γ < 5^n} hat5 n f γ * conj (hat5 n g γ) = ofInt (5^n) * ∑_{x < 5^n} f x * conj (g x)`. -/
theorem f5_plancherel (n : Nat) (f g : Nat → Cyc5) :
    c5FinSum (fun gam => Cyc5.mul (hat5 n f gam) (Cyc5.conj (hat5 n g gam))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (c5FinSum (fun x => Cyc5.mul (f x) (Cyc5.conj (g x))) (5 ^ n)) := by
  have h1 : ∀ gam, gam < 5 ^ n →
      Cyc5.mul (hat5 n f gam) (Cyc5.conj (hat5 n g gam)) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) := by
    intro gam _
    unfold hat5
    rw [c5FinSum_conj, ← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    rw [Cyc5.conj_mul, ← Cyc5.mul_assoc, Cyc5.mul_comm _ (Cyc5.conj (g x)), Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun gam => Cyc5.mul (Cyc5.conj (g x)) (Cyc5.mul (hat5 n f gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) =
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.mul (f x) (Cyc5.conj (g x))) := by
    intro x hx
    rw [c5FinSum_mul_left, f5_inversion n x f hx,
        Cyc5.mul_comm (Cyc5.conj (g x)), Cyc5.mul_assoc]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_left]

/-- **THEOREM 3 (EXACT GALOIS-TRACE PARSEVAL IDENTITY FOR INTEGER FUNCTIONS ON `F_5^n`)**:
    `∑_{γ < 5^n} galoisNorm (hat5 n (ofInt ∘ f) γ) = 2 * 5^n * ∑_{x < 5^n} (f x)^2`. -/
theorem f5_parseval_galoisNorm (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc5.galoisNorm (hat5 n (fun x => Cyc5.ofInt (f x)) gam)) (5 ^ n) =
      2 * (5 ^ n : Int) * intFinSum (fun x => f x * f x) (5 ^ n) := by
  have hp := f5_plancherel n (fun x => Cyc5.ofInt (f x)) (fun x => Cyc5.ofInt (f x))
  have hlin : ∀ (F : Nat → Cyc5) k,
      2 * (c5FinSum F k).a0 - (c5FinSum F k).a2 = intFinSum (fun i => 2 * (F i).a0 - (F i).a2) k := by
    intro F k
    induction k with
    | zero => simp [c5FinSum, intFinSum, Cyc5.zero]
    | succ r ihr =>
      simp only [c5FinSum, intFinSum, Cyc5.add, ← ihr]
      omega
  have hl := hlin (fun gam => Cyc5.mul (hat5 n (fun x => Cyc5.ofInt (f x)) gam)
                                       (Cyc5.conj (hat5 n (fun x => Cyc5.ofInt (f x)) gam))) (5 ^ n)
  rw [hp] at hl
  have hrhs : c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (Cyc5.ofInt (f x)))) (5 ^ n) =
              Cyc5.ofInt (intFinSum (fun x => f x * f x) (5 ^ n)) := by
    have haux : ∀ k, c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (Cyc5.ofInt (f x)))) k =
                     Cyc5.ofInt (intFinSum (fun x => f x * f x) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c5FinSum, intFinSum]
        rw [ihr]
        simp [Cyc5.ofInt, Cyc5.mul, Cyc5.conj, Cyc5.add]
    exact haux (5 ^ n)
  have hmul : Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (intFinSum (fun x => f x * f x) (5 ^ n))) =
      Cyc5.ofInt ((5 ^ n : Int) * intFinSum (fun x => f x * f x) (5 ^ n)) := by
    simp [Cyc5.ofInt, Cyc5.mul]
  rw [hrhs, hmul] at hl
  have hlhs : 2 * (Cyc5.ofInt ((5 ^ n : Int) * intFinSum (fun x => f x * f x) (5 ^ n))).a0 -
              (Cyc5.ofInt ((5 ^ n : Int) * intFinSum (fun x => f x * f x) (5 ^ n))).a2 =
              2 * (5 ^ n : Int) * intFinSum (fun x => f x * f x) (5 ^ n) := by
    simp only [Cyc5.ofInt]
    grind
  rw [hlhs] at hl
  exact hl.symm

/-- **THEOREM 4 (EXACT CONVOLUTION THEOREM ON `F_5^n`)**:
    `hat5 n (f5Conv n f g) γ = hat5 n f γ * hat5 n g γ`. -/
theorem f5_conv_hat (n gam : Nat) (f g : Nat → Cyc5) :
    hat5 n (f5Conv n f g) gam = Cyc5.mul (hat5 n f gam) (hat5 n g gam) := by
  unfold hat5 f5Conv
  have h1 : ∀ z, z < 5 ^ n →
      Cyc5.mul (c5FinSum (fun x => Cyc5.mul (f x) (g (f5Sub n z x))) (5 ^ n)) (chi5 n gam z) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.mul (f x) (chi5 n gam x))
                                  (Cyc5.mul (g (f5Sub n z x)) (chi5 n gam (f5Sub n z x)))) (5 ^ n) := by
    intro z hz
    rw [← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    have hchi : Cyc5.mul (chi5 n gam x) (chi5 n gam (f5Sub n z x)) = chi5 n gam z := by
      rw [← chi5_add_right, f5Add_sub_cancel n z x hz]
    rw [← hchi]
    exact Cyc5.mul_mul_mul_comm _ _ _ _
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun z => Cyc5.mul (Cyc5.mul (f x) (chi5 n gam x))
                                  (Cyc5.mul (g (f5Sub n z x)) (chi5 n gam (f5Sub n z x)))) (5 ^ n) =
      Cyc5.mul (Cyc5.mul (f x) (chi5 n gam x)) (c5FinSum (fun y => Cyc5.mul (g y) (chi5 n gam y)) (5 ^ n)) := by
    intro x _
    rw [c5FinSum_mul_left]
    unfold f5Sub
    rw [c5FinSum_f5Add_eq n (fun y => Cyc5.mul (g y) (chi5 n gam y)) (f5Neg n x)]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_right]

end Erdos142.Cyc5Harmonic
