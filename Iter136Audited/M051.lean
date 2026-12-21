set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M051 — Exact `Z[ζ_7]` 3-Tensor Analytic Rank, Lovett's Bound, and Diagonal Cubic Bias

- **Original atlas filename:** `F7_Symm3Tensor_AnalyticRank.lean`
- **Namespace:** `Erdos142.F7Symm3TensorAnalyticRank`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4.36.0 tactic and library-name incompatibilities
(same-line `;` sequencing after `have ... := by ...`, `natFinSum_swap` / `c7FinSum_swap`
base cases, `Nat.cast_add` vs `Int.natCast_add`, `Int.ofNat_pos.mpr`, nonlinear modular
arithmetic in `omega`, and `rw` matching direction in `trilin7_eq_f7Dot_sliceVecZ`).
No mathematical defects were found in any of the 52 original theorem statements.
All 52 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, together with supplementary nonvacuity and corollary
theorems (`encodeBase7_congr`, `f7Dot_pow7_left`, `nonvacuity_f7_linear_map_kernel_lb`,
`nonvacuity_lovett_arank_le_prank_f7`, `diagCubic3_bias3_eq`, and `diagCubic3_prank_lb`).

**Exact formal boundary:** This module machine-checks (1) the exact cyclotomic ring
`Z[ζ_7]` and additive vector space `F_7^n` with character orthogonality; (2) the exact
trilinear exponential-sum bias = zero-slice identity
`∑_{x,y,z ∈ F_7^n} ζ_7^{T(x,y,z)} = 7^n * zeroSlices3 n T` for every 3-tensor `T` over
`F_7^n` and its exact 3-axis permutation symmetry; (3) the pure-`Nat` subgroup kernel
pigeonhole inequality and Lovett's exact order-3 inequality `arank(T) <= prank(T)`
in cleared-exponent form `7^(2*n) <= 7^(r+s+t) * zeroSlices3 n T` (with explicit
nonvacuity on `diagTensor3` for all `n <= r + s + t`); and (4) the exact zero-slice
count `zeroSlices3 n diagTensor3 = 13^n` (bias `(13/49)^n`) and implied linear
partition-rank lower bound `2 * n < 3 * (r + s + t)` (`n >= 1`) for the diagonal
3-tensor `D_n(x, y, z) = ∑_{i < n} x_i y_i z_i mod 7`. It does not formalize converse
partition-rank-by-analytic-rank bounds (Janzer/Milićević/Cohen–Moshkovitz), higher-order
`d >= 4` tensors, or Gowers `U^4` inverse / 5-AP density-increment bounds.
-/

namespace Erdos142.F7Symm3TensorAnalyticRank


/-! ### Part 1: Exact `Z[ζ_7]` Ring, Finite Sums & `F_7^n` Vector Space -/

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

theorem add_zero (u : Cyc7) : add u zero = u := by
  cases u
  simp [add, zero]

theorem zero_add (u : Cyc7) : add zero u = u := by
  cases u
  simp [add, zero]

theorem mul_zero (u : Cyc7) : mul u zero = zero := by
  cases u
  simp [mul, zero]

theorem zero_mul (u : Cyc7) : mul zero u = zero := by
  cases u
  simp [mul, zero]

theorem mul_add (u v w : Cyc7) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u; cases v; cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc7) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u; cases v; cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  injection h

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
  unfold zetaPow
  simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

end Cyc7

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_right c f k, Nat.add_mul]

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → natFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [natFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : natFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc natFinSum (fun i => if i = M then g i else 0) M
            = natFinSum (fun _ => 0) M := natFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := natFinSum_zero M
      simp [hz]
    · simp [heq, natFinSum_indicator g x0 M (by omega)]

theorem natFinSum_mod7_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 7 = g i % 7) → natFinSum f k % 7 = natFinSum g k % 7
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [Nat.add_mod, natFinSum_mod7_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

theorem natFinSum_base7_split (f : Nat → Nat) :
    ∀ m, natFinSum f (7 * m) = natFinSum (fun r => natFinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [natFinSum]
  | m + 1 => by
    have h1 : 7 * (m + 1) = (7 * m + 6) + 1 := by omega
    rw [h1]
    simp only [natFinSum]
    rw [natFinSum_base7_split f m]
    simp only [natFinSum]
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
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_left c f k, Cyc7.mul_add]

theorem c7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul (f i) c) k = Cyc7.mul (c7FinSum f k) c
  | 0 => by simp [c7FinSum, Cyc7.zero_mul]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_right c f k, Cyc7.add_mul]

theorem c7FinSum_swap (F : Nat → Nat → Cyc7) :
    ∀ m k, c7FinSum (fun i => c7FinSum (fun j => F i j) k) m =
           c7FinSum (fun j => c7FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c7FinSum]
    induction k with
    | zero => rfl
    | succ r ih =>
      simp only [c7FinSum]
      rw [← ih, Cyc7.add_zero]
  | m + 1, k => by
    simp only [c7FinSum]
    rw [c7FinSum_swap F m k, c7FinSum_add (fun j => c7FinSum (fun i => F i j) m) (fun j => F m j) k]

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

def getDigit7 (x i : Nat) : Nat := (x / 7 ^ i) % 7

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

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add]
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem f7Add_zero_right : ∀ n x, x < 7 ^ n → f7Add n x 0 = x
  | 0, x, hx => by
    simp at hx
    simp [f7Add, hx]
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

theorem f7Sub_eq_zero_iff (n a b : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) : f7Sub n a b = 0 ↔ a = b := by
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

theorem natFinSum_f7Add_eq :
    ∀ n (f : Nat → Nat) (t : Nat), natFinSum (fun x => f (f7Add n x t)) (7 ^ n) = natFinSum f (7 ^ n)
  | 0, f, t => by simp [natFinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, natFinSum_base7_split, natFinSum_base7_split]
    have hin : ∀ r, r < 7 →
        natFinSum (fun q => f (f7Add (n + 1) (r + 7 * q) t)) (7 ^ n) =
        natFinSum (fun q => f ((r + t % 7) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 7 ^ n →
          f (f7Add (n + 1) (r + 7 * q) t) = f ((r + t % 7) % 7 + 7 * f7Add n q (t / 7)) := by
        intro q _
        simp only [f7Add]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [natFinSum_congr (7 ^ n) hc]
      exact natFinSum_f7Add_eq n (fun q => f ((r + t % 7) % 7 + 7 * q)) (t / 7)
    rw [natFinSum_congr 7 hin]
    let S : Nat → Nat := fun r => natFinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    change natFinSum (fun r => S ((r + t % 7) % 7)) 7 = natFinSum S 7
    match ht with
    | Or.inl h0 =>
      simp [h0, natFinSum]
    | Or.inr (Or.inl h1) =>
      simp [h1, natFinSum]
      omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp [h2, natFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp [h3, natFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) =>
      simp [h4, natFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) =>
      simp [h5, natFinSum]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) =>
      simp [h6, natFinSum]
      omega

theorem chi7_sum_single_1d :
    ∀ d : Fin 7, c7FinSum (fun r => Cyc7.zetaPow (d.val * r)) 7 = if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

theorem chi7_sum_single :
    ∀ n c, c < 7 ^ n →
      c7FinSum (fun x => Cyc7.zetaPow (f7Dot n c x)) (7 ^ n) =
      if c = 0 then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c7FinSum, f7Dot, Cyc7.zetaPow, Cyc7.ofInt, Cyc7.zero_add, Cyc7.one]
  | n + 1, c, hc => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, c7FinSum_base7_split]
    have hsplit : ∀ r, r < 7 →
        c7FinSum (fun q => Cyc7.zetaPow (f7Dot (n + 1) c (r + 7 * q))) (7 ^ n) =
        Cyc7.mul (Cyc7.zetaPow ((c % 7) * r)) (c7FinSum (fun q => Cyc7.zetaPow (f7Dot n (c / 7) q)) (7 ^ n)) := by
      intro r hr
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n)
      intro q _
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
        have hp : (7 : Int) * (7 ^ n : Int) = (7 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        subst hc0
        simp only [Nat.zero_mod, Nat.zero_div, ite_true, Cyc7.ofInt, Cyc7.mul,
                   Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
        rw [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

theorem getDigit7_f7Add :
    ∀ n x y i, i < n → getDigit7 (f7Add n x y) i = (getDigit7 x i + getDigit7 y i) % 7
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, y, 0, _ => by
    simp only [getDigit7, Nat.pow_zero, Nat.div_one, f7Add]
    omega
  | n + 1, x, y, i + 1, hi => by
    have ih := getDigit7_f7Add n (x / 7) (y / 7) i (by omega)
    have hshift : ∀ z, getDigit7 z (i + 1) = getDigit7 (z / 7) i := fun z => by
      unfold getDigit7
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hshift (f7Add (n + 1) x y), hshift x, hshift y]
    simp only [f7Add]
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hd]
    exact ih

theorem f7Dot_eq_natFinSum :
    ∀ n a x, f7Dot n a x = natFinSum (fun i => getDigit7 a i * getDigit7 x i) n % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_eq_natFinSum n (a / 7) (x / 7)]
    have hshift : ∀ k, natFinSum (fun i => getDigit7 a i * getDigit7 x i) (k + 1) =
                       (a % 7) * (x % 7) + natFinSum (fun i => getDigit7 (a / 7) i * getDigit7 (x / 7) i) k := by
      intro k
      induction k with
      | zero => simp [natFinSum, getDigit7]
      | succ r ihr =>
        change natFinSum (fun i => getDigit7 a i * getDigit7 x i) (r + 1) +
               getDigit7 a (r + 1) * getDigit7 x (r + 1) =
               (a % 7) * (x % 7) +
               (natFinSum (fun i => getDigit7 (a / 7) i * getDigit7 (x / 7) i) r +
                getDigit7 (a / 7) r * getDigit7 (x / 7) r)
        rw [ihr]
        have hga : getDigit7 a (r + 1) = getDigit7 (a / 7) r := by
          unfold getDigit7
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        have hgx : getDigit7 x (r + 1) = getDigit7 (x / 7) r := by
          unfold getDigit7
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hga, hgx]
        omega
    rw [hshift n, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]


/-! ### Part 2: Exact `Z[ζ_7]` Trilinear Bias = Zero-Slice Identity & 3-Axis Symmetry -/

def trilin7 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z : Nat) : Nat :=
  natFinSum (fun i => natFinSum (fun j => natFinSum (fun k =>
    T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n) n % 7

def sliceCoordZ (n : Nat) (T : Nat → Nat → Nat → Nat) (x y k : Nat) : Nat :=
  natFinSum (fun i => natFinSum (fun j => T i j k * getDigit7 x i * getDigit7 y j) n) n % 7

def encodeBase7 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeBase7 f k + (f k % 7) * 7 ^ k

theorem encodeBase7_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 7 = g i % 7) → encodeBase7 f k = encodeBase7 g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [encodeBase7]
    rw [encodeBase7_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem encodeBase7_lt (f : Nat → Nat) : ∀ k, encodeBase7 f k < 7 ^ k
  | 0 => by simp [encodeBase7]
  | k + 1 => by
    simp only [encodeBase7, Nat.pow_succ]
    have h1 := encodeBase7_lt f k
    have h2 : f k % 7 <= 6 := by omega
    have h3 : (f k % 7) * 7 ^ k <= 6 * 7 ^ k := Nat.mul_le_mul_right (7 ^ k) h2
    omega

theorem getDigit7_encodeBase7 (f : Nat → Nat) :
    ∀ k i, i < k → getDigit7 (encodeBase7 f k) i = f i % 7
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    simp only [encodeBase7]
    by_cases heq : i = k
    · subst heq
      unfold getDigit7
      have hdiv : (encodeBase7 f i + (f i % 7) * 7 ^ i) / 7 ^ i = f i % 7 := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt (encodeBase7_lt f i), Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
    · have ih := getDigit7_encodeBase7 f k i (by omega)
      unfold getDigit7 at ih ⊢
      have hsplit : 7 ^ k = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by
        have he : k = 1 + (k - 1 - i) + i := by omega
        calc 7 ^ k = 7 ^ (1 + (k - 1 - i) + i) := congrArg (7 ^ ·) he
          _ = 7 ^ 1 * 7 ^ (k - 1 - i) * 7 ^ i := by rw [Nat.pow_add, Nat.pow_add]
          _ = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by rw [Nat.pow_one]
      have hdiv : (encodeBase7 f k + (f k % 7) * 7 ^ k) / 7 ^ i =
          encodeBase7 f k / 7 ^ i + 7 * ((f k % 7) * 7 ^ (k - 1 - i)) := by
        have hm : (f k % 7) * 7 ^ k = (7 * ((f k % 7) * 7 ^ (k - 1 - i))) * 7 ^ i := by
          rw [hsplit]
          grind
        rw [hm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih

theorem encodeBase7_eq_zero_iff (f : Nat → Nat) :
    ∀ k, encodeBase7 f k = 0 ↔ ∀ i, i < k → f i % 7 = 0
  | 0 => by simp [encodeBase7]
  | k + 1 => by
    simp only [encodeBase7]
    constructor
    · intro h0 i hi
      have h1 : encodeBase7 f k = 0 := by omega
      have h2 : (f k % 7) * 7 ^ k = 0 := by omega
      have hfk : f k % 7 = 0 := by
        have hp : 0 < 7 ^ k := Nat.pow_pos (by omega)
        exact (Nat.mul_eq_zero.mp h2).resolve_right (by omega)
      by_cases heq : i = k
      · subst heq
        exact hfk
      · exact (encodeBase7_eq_zero_iff f k).mp h1 i (by omega)
    · intro hall
      have h1 := (encodeBase7_eq_zero_iff f k).mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have h2 := hall k (Nat.lt_succ_self k)
      rw [h1, h2]
      simp

def sliceVecZ (n : Nat) (T : Nat → Nat → Nat → Nat) (x y : Nat) : Nat :=
  encodeBase7 (sliceCoordZ n T x y) n

def zeroSlices3 (n : Nat) (T : Nat → Nat → Nat → Nat) : Nat :=
  natFinSum (fun x => natFinSum (fun y => if sliceVecZ n T x y = 0 then 1 else 0) (7 ^ n)) (7 ^ n)

def bias3C7 (n : Nat) (T : Nat → Nat → Nat → Nat) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun y => c7FinSum (fun z => Cyc7.zetaPow (trilin7 n T x y z)) (7 ^ n)) (7 ^ n)) (7 ^ n)

theorem trilin7_eq_f7Dot_sliceVecZ (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z : Nat) :
    trilin7 n T x y z = f7Dot n (sliceVecZ n T x y) z := by
  rw [f7Dot_eq_natFinSum]
  unfold trilin7
  have h1 : natFinSum (fun k => getDigit7 (sliceVecZ n T x y) k * getDigit7 z k) n % 7 =
            natFinSum (fun k => natFinSum (fun i => natFinSum (fun j =>
              T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n) n % 7 := by
    apply natFinSum_mod7_congr n
    intro k hk
    unfold sliceVecZ
    rw [getDigit7_encodeBase7 (sliceCoordZ n T x y) n k hk]
    unfold sliceCoordZ
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natFinSum_mul_right]
    congr 1
    apply natFinSum_congr n
    intro i _
    rw [← natFinSum_mul_right]
  rw [h1]
  congr 1
  symm
  rw [natFinSum_swap]
  apply natFinSum_congr n
  intro i _
  rw [natFinSum_swap]

/-- **EXACT `Z[ζ_7]` TRILINEAR BIAS = ZERO-SLICE IDENTITY**:
    `∑_{x,y,z < 7^n} ζ_7^{T(x,y,z)} = ofInt (7^n * zeroSlices3 n T)` (always a nonnegative integer). -/
theorem bias3_eq_zero_slices (n : Nat) (T : Nat → Nat → Nat → Nat) :
    bias3C7 n T = Cyc7.ofInt ((7 ^ n * zeroSlices3 n T : Nat) : Int) := by
  unfold bias3C7
  have h1 : ∀ x y, x < 7 ^ n → y < 7 ^ n →
      c7FinSum (fun z => Cyc7.zetaPow (trilin7 n T x y z)) (7 ^ n) =
      Cyc7.ofInt (if sliceVecZ n T x y = 0 then (7 ^ n : Int) else 0) := by
    intro x y _ _
    rw [c7FinSum_congr (7 ^ n) (fun z _ => by rw [trilin7_eq_f7Dot_sliceVecZ n T x y z]),
        chi7_sum_single n (sliceVecZ n T x y) (encodeBase7_lt _ n)]
    by_cases h0 : sliceVecZ n T x y = 0 <;> simp [h0, Cyc7.ofInt, Cyc7.zero]
  rw [c7FinSum_congr (7 ^ n) (fun x hx => c7FinSum_congr (7 ^ n) (fun y hy => h1 x y hx hy))]
  have hpull : ∀ (F : Nat → Nat) k,
      c7FinSum (fun i => Cyc7.ofInt (F i : Int)) k = Cyc7.ofInt (natFinSum F k : Int) := by
    intro F k
    induction k with
    | zero => rfl
    | succ q ih =>
      simp only [c7FinSum, natFinSum]
      rw [ih]
      simp [Cyc7.ofInt, Cyc7.add, Int.natCast_add]
  have h2d : c7FinSum (fun x => c7FinSum (fun y =>
               Cyc7.ofInt (if sliceVecZ n T x y = 0 then (7 ^ n : Int) else 0)) (7 ^ n)) (7 ^ n) =
             Cyc7.ofInt (natFinSum (fun x => natFinSum (fun y =>
               if sliceVecZ n T x y = 0 then 7 ^ n else 0) (7 ^ n)) (7 ^ n) : Int) := by
    have hrew : ∀ x, x < 7 ^ n →
        c7FinSum (fun y => Cyc7.ofInt (if sliceVecZ n T x y = 0 then (7 ^ n : Int) else 0)) (7 ^ n) =
        Cyc7.ofInt (natFinSum (fun y => if sliceVecZ n T x y = 0 then 7 ^ n else 0) (7 ^ n) : Int) := by
      intro x _
      rw [← hpull (fun y => if sliceVecZ n T x y = 0 then 7 ^ n else 0) (7 ^ n)]
      apply c7FinSum_congr (7 ^ n)
      intro y _
      by_cases h0 : sliceVecZ n T x y = 0 <;> simp [h0]
    rw [c7FinSum_congr (7 ^ n) hrew, hpull]
  rw [h2d]
  congr 1
  congr 1
  unfold zeroSlices3
  rw [← natFinSum_mul_left]
  apply natFinSum_congr (7 ^ n)
  intro x _
  rw [← natFinSum_mul_left]
  apply natFinSum_congr (7 ^ n)
  intro y _
  by_cases h0 : sliceVecZ n T x y = 0 <;> simp [h0]

/-- **EXACT 3-AXIS PERMUTATION SYMMETRY OF ZERO-SLICES**:
    `T_{ijk}`, `T_{ikj}`, and `T_{kji}` have identical zero-slice counts. -/
theorem zeroSlices3_axis_symmetry (n : Nat) (T : Nat → Nat → Nat → Nat) :
    zeroSlices3 n T = zeroSlices3 n (fun i j k => T i k j) ∧
    zeroSlices3 n T = zeroSlices3 n (fun i j k => T k j i) := by
  constructor
  · have hb : bias3C7 n T = bias3C7 n (fun i j k => T i k j) := by
      unfold bias3C7
      apply c7FinSum_congr (7 ^ n)
      intro x _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n)
      intro z _
      apply c7FinSum_congr (7 ^ n)
      intro y _
      congr 1
      unfold trilin7
      apply natFinSum_mod7_congr n
      intro i _
      rw [natFinSum_swap]
      apply natFinSum_mod7_congr n
      intro k _
      apply natFinSum_mod7_congr n
      intro j _
      congr 1
      grind
    rw [bias3_eq_zero_slices, bias3_eq_zero_slices] at hb
    have hinj := Cyc7.ofInt_inj hb
    have hnat : 7 ^ n * zeroSlices3 n T = 7 ^ n * zeroSlices3 n (fun i j k => T i k j) := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hnat
  · have hb : bias3C7 n T = bias3C7 n (fun i j k => T k j i) := by
      unfold bias3C7
      have h1 : ∀ x, x < 7 ^ n →
          c7FinSum (fun y => c7FinSum (fun z => Cyc7.zetaPow (trilin7 n T x y z)) (7 ^ n)) (7 ^ n) =
          c7FinSum (fun z => c7FinSum (fun y => Cyc7.zetaPow (trilin7 n T x y z)) (7 ^ n)) (7 ^ n) :=
        fun x _ => c7FinSum_swap _ (7 ^ n) (7 ^ n)
      rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n)
      intro z _
      rw [c7FinSum_swap]
      apply c7FinSum_congr (7 ^ n)
      intro y _
      apply c7FinSum_congr (7 ^ n)
      intro x _
      congr 1
      unfold trilin7
      have hsw1 : ∀ i, i < n →
          natFinSum (fun j => natFinSum (fun k =>
            T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n =
          natFinSum (fun k => natFinSum (fun j =>
            T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n :=
        fun i _ => natFinSum_swap _ n n
      rw [natFinSum_congr n hsw1, natFinSum_swap]
      apply natFinSum_mod7_congr n
      intro k _
      rw [natFinSum_swap]
      apply natFinSum_mod7_congr n
      intro j _
      apply natFinSum_mod7_congr n
      intro i _
      congr 1
      grind
    rw [bias3_eq_zero_slices, bias3_eq_zero_slices] at hb
    have hinj := Cyc7.ofInt_inj hb
    have hnat : 7 ^ n * zeroSlices3 n T = 7 ^ n * zeroSlices3 n (fun i j k => T k j i) := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hnat


/-! ### Part 3: Pure-Nat Linear-Map Kernel Pigeonhole & Lovett's Theorem (`arank <= prank`) -/

/-- Pure-Nat pigeonhole on additive maps from a subgroup `V ⊆ F_7^n` into `F_7^t`:
    `7^t * |{u ∈ V : L u = 0}| >= |V|`. -/
theorem f7_linear_map_kernel_lb (n t : Nat) (V : Nat → Bool) (L : Nat → Nat)
    (hV_sub : ∀ u v, u < 7 ^ n → v < 7 ^ n → V u = true → V v = true → V (f7Sub n u v) = true)
    (hL_lt : ∀ u, u < 7 ^ n → L u < 7 ^ t)
    (hL_sub : ∀ u v, u < 7 ^ n → v < 7 ^ n → L (f7Sub n u v) = f7Sub t (L u) (L v)) :
    natFinSum (fun u => if V u then 1 else 0) (7 ^ n) <=
      7 ^ t * natFinSum (fun u => if V u && decide (L u = 0) then 1 else 0) (7 ^ n) := by
  have hfib_sum : natFinSum (fun u => if V u then 1 else 0) (7 ^ n) =
      natFinSum (fun w => natFinSum (fun u => if V u && decide (L u = w) then 1 else 0) (7 ^ n)) (7 ^ t) := by
    rw [natFinSum_swap]
    apply natFinSum_congr (7 ^ n)
    intro u hu
    cases hVu : V u
    · simp [natFinSum_zero]
    · simp only [ite_true, Bool.true_and]
      have hw : ∀ w, w < 7 ^ t → (if decide (L u = w) then 1 else 0) = if w = L u then 1 else 0 := by
        intro w _
        by_cases heq : w = L u <;> simp [heq, eq_comm]
      rw [natFinSum_congr (7 ^ t) hw, natFinSum_indicator (fun _ => 1) (L u) (7 ^ t) (hL_lt u hu)]
  have hfib_le : ∀ w, w < 7 ^ t →
      natFinSum (fun u => if V u && decide (L u = w) then 1 else 0) (7 ^ n) <=
      natFinSum (fun u => if V u && decide (L u = 0) then 1 else 0) (7 ^ n) := by
    intro w _
    by_cases hex : ∃ u0, u0 < 7 ^ n ∧ V u0 = true ∧ L u0 = w
    · match hex with
      | ⟨u0, hu0, hVu0, hLu0⟩ =>
        rw [← natFinSum_f7Add_eq n (fun u => if V u && decide (L u = w) then 1 else 0) u0]
        apply natFinSum_mono (7 ^ n)
        intro v hv
        cases hVvu : V (f7Add n v u0)
        · simp
        · by_cases hLw : L (f7Add n v u0) = w
          · have hsub_eq : f7Sub n (f7Add n v u0) u0 = v := by
              unfold f7Sub
              rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n v hv]
            have hVv : V v = true := by
              rw [← hsub_eq]
              exact hV_sub _ u0 (f7Add_lt n _ _) hu0 hVvu hVu0
            have hLv0 : L v = 0 := by
              rw [← hsub_eq, hL_sub _ u0 (f7Add_lt n _ _) hu0, hLw, hLu0]
              exact f7Add_neg_self t w
            simp [hLw, hVv, hLv0]
          · simp [hLw]
    · have hz : natFinSum (fun u => if V u && decide (L u = w) then 1 else 0) (7 ^ n) = 0 := by
        calc natFinSum (fun u => if V u && decide (L u = w) then 1 else 0) (7 ^ n)
            = natFinSum (fun _ => 0) (7 ^ n) := natFinSum_congr (7 ^ n) (fun u hu => by
                cases hVu : V u
                · simp
                · by_cases hLw : L u = w
                  · exfalso
                    exact hex ⟨u, hu, hVu, hLw⟩
                  · simp [hLw])
          _ = 0 := natFinSum_zero (7 ^ n)
      omega
  rw [hfib_sum]
  have hs := natFinSum_mono (7 ^ t) hfib_le
  rw [natFinSum_const] at hs
  exact hs

/-- Helper: `encodeBase7` of a tuple of `m` linear forms over `F_7^n`. -/
def linMapTuple7 (n m : Nat) (coeffs : Nat → Nat) (u : Nat) : Nat :=
  encodeBase7 (fun j => f7Dot n (coeffs j) u) m

theorem f7Dot_sub_right (n a u v : Nat) : f7Dot n a (f7Sub n u v) = (f7Dot n a u + 6 * f7Dot n a v) % 7 := by
  have hadd : ∀ k c x y, f7Dot k c (f7Add k x y) = (f7Dot k c x + f7Dot k c y) % 7 := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      rfl
    | succ q ih =>
      intro c x y
      simp only [f7Add, f7Dot]
      have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add q (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
      have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add q (x / 7) (y / 7)) / 7 = f7Add q (x / 7) (y / 7) := by omega
      rw [hm, hd, ih (c / 7) (x / 7) (y / 7)]
      have hstep : ∀ A B D P Q : Nat,
          (A * ((B + D) % 7) + (P + Q) % 7) % 7 = ((A * B + P) % 7 + (A * D + Q) % 7) % 7 := by
        intro A B D P Q
        rw [← Nat.add_mod (A * B + P) (A * D + Q)]
        rw [Nat.add_mod (A * ((B + D) % 7)) ((P + Q) % 7), Nat.mod_mod,
            Nat.mul_mod A ((B + D) % 7), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        congr 1
        grind
      exact hstep (c % 7) (x % 7) (y % 7) (f7Dot q (c / 7) (x / 7)) (f7Dot q (c / 7) (y / 7))
  have hneg : ∀ k c x, f7Dot k c (f7Neg k x) = (6 * f7Dot k c x) % 7 := by
    intro k
    induction k with
    | zero =>
      intro _ _
      rfl
    | succ q ih =>
      intro c x
      simp only [f7Neg, f7Dot]
      have hm : ((7 - x % 7) % 7 + 7 * f7Neg q (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
      have hd : ((7 - x % 7) % 7 + 7 * f7Neg q (x / 7)) / 7 = f7Neg q (x / 7) := by omega
      rw [hm, hd, ih (c / 7) (x / 7)]
      have hneg_digit : (7 - x % 7) % 7 = (6 * (x % 7)) % 7 := by omega
      rw [hneg_digit]
      have hstep_neg : ∀ A B P : Nat,
          (A * ((6 * B) % 7) + (6 * P) % 7) % 7 = (6 * ((A * B + P) % 7)) % 7 := by
        intro A B P
        rw [Nat.add_mod (A * ((6 * B) % 7)) ((6 * P) % 7),
            Nat.mul_mod A ((6 * B) % 7), Nat.mod_mod, ← Nat.mul_mod,
            Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.mul_mod 6 ((A * B + P) % 7), Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        grind
      exact hstep_neg (c % 7) (x % 7) (f7Dot q (c / 7) (x / 7))
  unfold f7Sub
  rw [hadd, hneg, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem encodeBase7_sub (f g : Nat → Nat) :
    ∀ k, f7Sub k (encodeBase7 f k) (encodeBase7 g k) = encodeBase7 (fun j => (f j + 6 * g j) % 7) k := by
  have hdigit_ext : ∀ k a b, a < 7 ^ k → b < 7 ^ k → (∀ i, i < k → getDigit7 a i = getDigit7 b i) → a = b := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _
      simp at ha hb
      omega
    | succ q ih =>
      intro a b ha hb hd
      have h0 := hd 0 (Nat.zero_lt_succ q)
      simp only [getDigit7, Nat.pow_zero, Nat.div_one] at h0
      have hdiv : a / 7 = b / 7 := ih (a / 7) (b / 7)
        (by rw [Nat.pow_succ] at ha; omega)
        (by rw [Nat.pow_succ] at hb; omega)
        (fun i hi => by
          have h1 := hd (i + 1) (by omega)
          have hs : ∀ z, getDigit7 z (i + 1) = getDigit7 (z / 7) i := fun z => by
            unfold getDigit7
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rw [← hs a, ← hs b]
          exact h1)
      omega
  have hneg_dig : ∀ k x i, i < k → getDigit7 (f7Neg k x) i = (7 - getDigit7 x i) % 7 := by
    intro k
    induction k with
    | zero =>
      intro _ _ hi
      omega
    | succ q ih =>
      intro x i hi
      cases i with
      | zero =>
        simp only [getDigit7, Nat.pow_zero, Nat.div_one, f7Neg]
        omega
      | succ r =>
        have hs : ∀ z, getDigit7 z (r + 1) = getDigit7 (z / 7) r := fun z => by
          unfold getDigit7
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hs (f7Neg (q + 1) x), hs x]
        simp only [f7Neg]
        have hd : ((7 - x % 7) % 7 + 7 * f7Neg q (x / 7)) / 7 = f7Neg q (x / 7) := by omega
        rw [hd]
        exact ih (x / 7) r (by omega)
  intro k
  apply hdigit_ext k _ _ (f7Add_lt k _ _) (encodeBase7_lt _ k)
  intro i hi
  rw [getDigit7_f7Add k _ _ i hi, hneg_dig k _ i hi,
      getDigit7_encodeBase7 f k i hi, getDigit7_encodeBase7 g k i hi,
      getDigit7_encodeBase7 _ k i hi]
  omega

theorem f7_subspace_card_lb (n m : Nat) (coeffs : Nat → Nat) :
    7 ^ n <= 7 ^ m * natFinSum (fun u => if linMapTuple7 n m coeffs u = 0 then 1 else 0) (7 ^ n) := by
  have h := f7_linear_map_kernel_lb n m (fun _ => true) (linMapTuple7 n m coeffs)
    (fun _ _ _ _ _ _ => rfl)
    (fun u _ => encodeBase7_lt _ m)
    (fun u v _ _ => by
      unfold linMapTuple7
      rw [encodeBase7_sub]
      exact encodeBase7_congr m (fun j _ => by rw [f7Dot_sub_right, Nat.mod_mod]))
  simp only [ite_true, Bool.true_and, natFinSum_const, Nat.mul_one] at h
  have hre : natFinSum (fun u => if decide (linMapTuple7 n m coeffs u = 0) then 1 else 0) (7 ^ n) =
             natFinSum (fun u => if linMapTuple7 n m coeffs u = 0 then 1 else 0) (7 ^ n) :=
    natFinSum_congr (7 ^ n) (fun u _ => by by_cases h0 : linMapTuple7 n m coeffs u = 0 <;> simp [h0])
  rw [← hre]
  exact h

/-- Nonvacuity witness for `f7_linear_map_kernel_lb`: for every `(n, t)`, the full space
    `V = F_7^n` and the `t`-coordinate projection `linMapTuple7 n t (fun j => 7 ^ j)`
    satisfy all three subgroup/linearity hypotheses. -/
theorem nonvacuity_f7_linear_map_kernel_lb (n t : Nat) :
    ∃ (V : Nat → Bool) (L : Nat → Nat),
      (∀ u v, u < 7 ^ n → v < 7 ^ n → V u = true → V v = true → V (f7Sub n u v) = true) ∧
      (∀ u, u < 7 ^ n → L u < 7 ^ t) ∧
      (∀ u v, u < 7 ^ n → v < 7 ^ n → L (f7Sub n u v) = f7Sub t (L u) (L v)) := by
  refine ⟨fun _ => true, linMapTuple7 n t (fun j => 7 ^ j), ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _
    rfl
  · intro u _
    exact encodeBase7_lt _ t
  · intro u v _ _
    unfold linMapTuple7
    rw [encodeBase7_sub]
    exact encodeBase7_congr t (fun j _ => by rw [f7Dot_sub_right, Nat.mod_mod])

/-- **MAIN THEOREM 1 (LOVETT'S EXACT THEOREM `arank(T) <= prank(T)` OVER `F_7^n`)**:
    If on `V_x × V_y` (where `V_x = ker(r linear forms)` and `V_y = ker(s linear forms)`),
    `trilin7 n T x y z` agrees with a sum of `t` products `D j x y * <cz j, z>` with each
    `D j x ·` additive mod 7 in `y` (satisfied by every 3-tensor `T` of partition rank
    `<= r + s + t`), then `7 ^ (2 * n) <= 7 ^ (r + s + t) * zeroSlices3 n T`. -/
theorem lovett_arank_le_prank_f7 (n r s t : Nat) (T : Nat → Nat → Nat → Nat)
    (ax : Nat → Nat) (by_ : Nat → Nat) (cz : Nat → Nat) (D : Nat → Nat → Nat → Nat)
    (hD_lin_y : ∀ x j y1 y2, D j x (f7Sub n y1 y2) % 7 = (D j x y1 + 6 * D j x y2) % 7)
    (hdecomp : ∀ x y z, x < 7 ^ n → y < 7 ^ n → z < 7 ^ n →
      linMapTuple7 n r ax x = 0 → linMapTuple7 n s by_ y = 0 →
      trilin7 n T x y z = natFinSum (fun j => D j x y * f7Dot n (cz j) z) t % 7) :
    7 ^ (2 * n) <= 7 ^ (r + s + t) * zeroSlices3 n T := by
  let Vx : Nat → Bool := fun x => decide (linMapTuple7 n r ax x = 0)
  let Vy : Nat → Bool := fun y => decide (linMapTuple7 n s by_ y = 0)
  have hVx_lb := f7_subspace_card_lb n r ax
  have hVy_lb := f7_subspace_card_lb n s by_
  have hVy_sub : ∀ u v, u < 7 ^ n → v < 7 ^ n → Vy u = true → Vy v = true → Vy (f7Sub n u v) = true := by
    intro u v _ _ hu hv
    unfold Vy at hu hv ⊢
    simp only [decide_eq_true_eq] at hu hv ⊢
    unfold linMapTuple7 at hu hv ⊢
    have he : encodeBase7 (fun j => f7Dot n (by_ j) (f7Sub n u v)) s =
              f7Sub s (encodeBase7 (fun j => f7Dot n (by_ j) u) s)
                      (encodeBase7 (fun j => f7Dot n (by_ j) v) s) := by
      rw [encodeBase7_sub]
      exact encodeBase7_congr s (fun j _ => by rw [f7Dot_sub_right, Nat.mod_mod])
    rw [he, hu, hv]
    exact f7Add_neg_self s 0
  have hfiber_x : ∀ x, x < 7 ^ n → Vx x = true →
      natFinSum (fun y => if Vy y then 1 else 0) (7 ^ n) <=
      7 ^ t * natFinSum (fun y => if sliceVecZ n T x y = 0 then 1 else 0) (7 ^ n) := by
    intro x hx hVx
    let Lx : Nat → Nat := fun y => encodeBase7 (fun j => D j x y) t
    have hL_sub : ∀ u v, u < 7 ^ n → v < 7 ^ n → Lx (f7Sub n u v) = f7Sub t (Lx u) (Lx v) := by
      intro u v _ _
      unfold Lx
      rw [encodeBase7_sub]
      exact encodeBase7_congr t (fun j _ => by rw [hD_lin_y, Nat.mod_mod])
    have hker := f7_linear_map_kernel_lb n t Vy Lx hVy_sub (fun u _ => encodeBase7_lt _ t) hL_sub
    have hker_le : natFinSum (fun y => if Vy y && decide (Lx y = 0) then 1 else 0) (7 ^ n) <=
                   natFinSum (fun y => if sliceVecZ n T x y = 0 then 1 else 0) (7 ^ n) := by
      apply natFinSum_mono (7 ^ n)
      intro y hy
      cases hVy : Vy y
      · simp
      · by_cases hL0 : Lx y = 0
        · have hDj0 : ∀ j, j < t → D j x y % 7 = 0 := (encodeBase7_eq_zero_iff (fun j => D j x y) t).mp hL0
          have htr0 : ∀ z, z < 7 ^ n → trilin7 n T x y z = 0 := by
            intro z hz
            have hVx_eq : linMapTuple7 n r ax x = 0 := by
              unfold Vx at hVx
              exact of_decide_eq_true hVx
            have hVy_eq : linMapTuple7 n s by_ y = 0 := by
              unfold Vy at hVy
              exact of_decide_eq_true hVy
            rw [hdecomp x y z hx hy hz hVx_eq hVy_eq]
            have hzsum : natFinSum (fun j => D j x y * f7Dot n (cz j) z) t % 7 =
                         natFinSum (fun _ => 0) t % 7 := by
              apply natFinSum_mod7_congr t
              intro j hj
              rw [Nat.mul_mod, hDj0 j hj]
              simp
            rw [hzsum, natFinSum_zero]
          have hsv0 : sliceVecZ n T x y = 0 := by
            have hsum := chi7_sum_single n (sliceVecZ n T x y) (encodeBase7_lt _ n)
            have hones_k : ∀ k, c7FinSum (fun _ => Cyc7.one) k = Cyc7.ofInt (k : Int) := by
              intro k
              induction k with
              | zero => rfl
              | succ q ih =>
                simp only [c7FinSum]
                rw [ih]
                simp [Cyc7.ofInt, Cyc7.one, Cyc7.add, Int.natCast_add]
            have hones : c7FinSum (fun z => Cyc7.zetaPow (f7Dot n (sliceVecZ n T x y) z)) (7 ^ n) =
                         Cyc7.ofInt (7 ^ n : Int) := by
              have hc : ∀ z, z < 7 ^ n → Cyc7.zetaPow (f7Dot n (sliceVecZ n T x y) z) = Cyc7.one :=
                fun z hz => by
                  rw [← trilin7_eq_f7Dot_sliceVecZ n T x y z, htr0 z hz]
                  rfl
              rw [c7FinSum_congr (7 ^ n) hc, hones_k (7 ^ n)]
              rfl
            rw [hones] at hsum
            by_cases h0 : sliceVecZ n T x y = 0
            · exact h0
            · simp only [h0, ite_false] at hsum
              have hinj : (7 : Int) ^ n = 0 := Cyc7.ofInt_inj hsum
              have hp : (0 : Int) < (7 : Int) ^ n := by
                have hnat : 0 < (7 : Nat) ^ n := Nat.pow_pos (by omega)
                have hpos : (0 : Int) < ((7 ^ n : Nat) : Int) := Int.natCast_pos.mpr hnat
                simpa [Int.natCast_pow] using hpos
              omega
          simp [hL0, hsv0]
        · simp [hL0]
    exact Nat.le_trans hker (Nat.mul_le_mul_left (7 ^ t) hker_le)
  have hsum_x : natFinSum (fun x => if Vx x then 1 else 0) (7 ^ n) *
                natFinSum (fun y => if Vy y then 1 else 0) (7 ^ n) <=
                7 ^ t * zeroSlices3 n T := by
    rw [← natFinSum_mul_right]
    unfold zeroSlices3
    rw [← natFinSum_mul_left]
    apply natFinSum_mono (7 ^ n)
    intro x hx
    cases hVx : Vx x
    · simp
    · simp only [ite_true, Nat.one_mul]
      exact hfiber_x x hx hVx
  have hVx_eq : natFinSum (fun x => if Vx x then 1 else 0) (7 ^ n) =
                natFinSum (fun x => if linMapTuple7 n r ax x = 0 then 1 else 0) (7 ^ n) :=
    natFinSum_congr (7 ^ n) (fun x _ => by unfold Vx; by_cases h0 : linMapTuple7 n r ax x = 0 <;> simp [h0])
  have hVy_eq : natFinSum (fun y => if Vy y then 1 else 0) (7 ^ n) =
                natFinSum (fun y => if linMapTuple7 n s by_ y = 0 then 1 else 0) (7 ^ n) :=
    natFinSum_congr (7 ^ n) (fun y _ => by unfold Vy; by_cases h0 : linMapTuple7 n s by_ y = 0 <;> simp [h0])
  rw [hVx_eq, hVy_eq] at hsum_x
  have hmul_rs := Nat.mul_le_mul hVx_lb hVy_lb
  have hL_pow : 7 ^ n * 7 ^ n = 7 ^ (2 * n) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hR_re : 7 ^ r * natFinSum (fun u => if linMapTuple7 n r ax u = 0 then 1 else 0) (7 ^ n) *
               (7 ^ s * natFinSum (fun u => if linMapTuple7 n s by_ u = 0 then 1 else 0) (7 ^ n)) =
               7 ^ (r + s) * (natFinSum (fun u => if linMapTuple7 n r ax u = 0 then 1 else 0) (7 ^ n) *
                              natFinSum (fun u => if linMapTuple7 n s by_ u = 0 then 1 else 0) (7 ^ n)) := by
    rw [Nat.pow_add]
    grind
  rw [hL_pow, hR_re] at hmul_rs
  have hcomb := Nat.le_trans hmul_rs (Nat.mul_le_mul_left (7 ^ (r + s)) hsum_x)
  have hpow_rst : 7 ^ (r + s) * (7 ^ t * zeroSlices3 n T) = 7 ^ (r + s + t) * zeroSlices3 n T := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [hpow_rst] at hcomb
  exact hcomb


/-! ### Part 4: Exact Diagonal 3-Tensor Bias (`zeroSlices3 n D_n = 13^n`) & Partition-Rank Corollary -/

def diagTensor3 (i j k : Nat) : Nat := if i = j ∧ j = k then 1 else 0

theorem diagTensor3_sliceCoordZ (n x y k : Nat) (hk : k < n) :
    sliceCoordZ n diagTensor3 x y k = (getDigit7 x k * getDigit7 y k) % 7 := by
  unfold sliceCoordZ
  have h1 : ∀ i, i < n →
      natFinSum (fun j => diagTensor3 i j k * getDigit7 x i * getDigit7 y j) n =
      if i = k then getDigit7 x k * getDigit7 y k else 0 := by
    intro i _
    by_cases hik : i = k
    · subst hik
      have h2 : ∀ j, j < n →
          diagTensor3 i j i * getDigit7 x i * getDigit7 y j =
          if j = i then getDigit7 x i * getDigit7 y i else 0 := by
        intro j _
        by_cases hji : j = i
        · subst hji
          simp [diagTensor3]
        · simp [diagTensor3, hji]
      rw [natFinSum_congr n h2, natFinSum_indicator (fun _ => getDigit7 x i * getDigit7 y i) i n hk]
      simp
    · have hz : natFinSum (fun j => diagTensor3 i j k * getDigit7 x i * getDigit7 y j) n = 0 := by
        calc natFinSum (fun j => diagTensor3 i j k * getDigit7 x i * getDigit7 y j) n
            = natFinSum (fun _ => 0) n := natFinSum_congr n (fun j _ => by
                have hne : ¬(i = j ∧ j = k) := by omega
                simp [diagTensor3, hne])
          _ = 0 := natFinSum_zero n
      simp [hz, hik]
  rw [natFinSum_congr n h1, natFinSum_indicator (fun _ => getDigit7 x k * getDigit7 y k) k n hk]

/-- **MAIN THEOREM 2 (EXACT DIAGONAL 3-TENSOR ZERO-SLICE COUNT `zeroSlices3 n D_n = 13^n`)**:
    Proves unconditionally that `D_n(x, y, z) = ∑_{i < n} x_i y_i z_i mod 7` has exact zero-slice
    count `13^n`, corresponding to normalized bias `(13/49)^n`. -/
theorem diagCubic3_zeroSlices_eq_13_pow :
    ∀ n, zeroSlices3 n diagTensor3 = 13 ^ n
  | 0 => by simp [zeroSlices3, natFinSum, sliceVecZ, encodeBase7]
  | n + 1 => by
    have ih := diagCubic3_zeroSlices_eq_13_pow n
    have hiff : ∀ x y, sliceVecZ (n + 1) diagTensor3 x y = 0 ↔
                       ((x % 7) * (y % 7)) % 7 = 0 ∧ sliceVecZ n diagTensor3 (x / 7) (y / 7) = 0 := by
      intro x y
      unfold sliceVecZ
      rw [encodeBase7_eq_zero_iff, encodeBase7_eq_zero_iff]
      constructor
      · intro hall
        constructor
        · have h0 := hall 0 (Nat.zero_lt_succ n)
          rw [diagTensor3_sliceCoordZ (n + 1) x y 0 (Nat.zero_lt_succ n)] at h0
          simp only [getDigit7, Nat.pow_zero, Nat.div_one, Nat.mod_mod] at h0
          exact h0
        · intro i hi
          have h1 := hall (i + 1) (by omega)
          rw [diagTensor3_sliceCoordZ (n + 1) x y (i + 1) (by omega)] at h1
          rw [diagTensor3_sliceCoordZ n (x / 7) (y / 7) i hi]
          have hs : ∀ z, getDigit7 z (i + 1) = getDigit7 (z / 7) i := fun z => by
            unfold getDigit7
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rw [hs x, hs y] at h1
          exact h1
      · intro ⟨h0, hrest⟩ i hi
        cases i with
        | zero =>
          rw [diagTensor3_sliceCoordZ (n + 1) x y 0 (Nat.zero_lt_succ n)]
          simp only [getDigit7, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
          exact h0
        | succ r =>
          have hr := hrest r (by omega)
          rw [diagTensor3_sliceCoordZ n (x / 7) (y / 7) r (by omega)] at hr
          rw [diagTensor3_sliceCoordZ (n + 1) x y (r + 1) hi]
          have hs : ∀ z, getDigit7 z (r + 1) = getDigit7 (z / 7) r := fun z => by
            unfold getDigit7
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          rw [hs x, hs y]
          exact hr
    unfold zeroSlices3
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, natFinSum_base7_split]
    have hsplit : ∀ rx, rx < 7 →
        natFinSum (fun qx => natFinSum (fun y =>
          if sliceVecZ (n + 1) diagTensor3 (rx + 7 * qx) y = 0 then 1 else 0) (7 * 7 ^ n)) (7 ^ n) =
        natFinSum (fun ry => if (rx * ry) % 7 = 0 then 1 else 0) 7 * zeroSlices3 n diagTensor3 := by
      intro rx hrx
      have h1 : ∀ qx, qx < 7 ^ n →
          natFinSum (fun y => if sliceVecZ (n + 1) diagTensor3 (rx + 7 * qx) y = 0 then 1 else 0) (7 * 7 ^ n) =
          natFinSum (fun ry => if (rx * ry) % 7 = 0 then 1 else 0) 7 *
          natFinSum (fun qy => if sliceVecZ n diagTensor3 qx qy = 0 then 1 else 0) (7 ^ n) := by
        intro qx _
        rw [natFinSum_base7_split, ← natFinSum_mul_right]
        apply natFinSum_congr 7
        intro ry hry
        have h2 : ∀ qy, qy < 7 ^ n →
            (if sliceVecZ (n + 1) diagTensor3 (rx + 7 * qx) (ry + 7 * qy) = 0 then 1 else 0) =
            (if (rx * ry) % 7 = 0 then 1 else 0) * (if sliceVecZ n diagTensor3 qx qy = 0 then 1 else 0) := by
          intro qy _
          have hmx : (rx + 7 * qx) % 7 = rx := by omega
          have hdx : (rx + 7 * qx) / 7 = qx := by omega
          have hmy : (ry + 7 * qy) % 7 = ry := by omega
          have hdy : (ry + 7 * qy) / 7 = qy := by omega
          have hiff_xy := hiff (rx + 7 * qx) (ry + 7 * qy)
          rw [hmx, hdx, hmy, hdy] at hiff_xy
          by_cases p1 : (rx * ry) % 7 = 0 <;> by_cases p2 : sliceVecZ n diagTensor3 qx qy = 0 <;>
            simp [hiff_xy, p1, p2]
        rw [natFinSum_congr (7 ^ n) h2, natFinSum_mul_left]
      rw [natFinSum_congr (7 ^ n) h1, natFinSum_mul_left]
      rfl
    rw [natFinSum_congr 7 hsplit, natFinSum_mul_right, ih]
    have h13 : natFinSum (fun rx => natFinSum (fun ry => if (rx * ry) % 7 = 0 then 1 else 0) 7) 7 = 13 := by
      decide
    rw [h13, Nat.pow_succ, Nat.mul_comm]

/-- Exact `Z[ζ_7]` exponential-sum bias of the diagonal 3-tensor `D_n`:
    `∑_{x,y,z ∈ F_7^n} ζ_7^{D_n(x,y,z)} = 7^n * 13^n`. -/
theorem diagCubic3_bias3_eq (n : Nat) :
    bias3C7 n diagTensor3 = Cyc7.ofInt ((7 ^ n * 13 ^ n : Nat) : Int) := by
  rw [bias3_eq_zero_slices, diagCubic3_zeroSlices_eq_13_pow]

/-- Standard basis inner product on `F_7^n`: `⟨e_j, u⟩ = u_j` for every `j < n`. -/
theorem f7Dot_pow7_left (n j u : Nat) (hj : j < n) :
    f7Dot n (7 ^ j) u = getDigit7 u j := by
  rw [f7Dot_eq_natFinSum]
  have hterm : ∀ i, i < n →
      getDigit7 (7 ^ j) i * getDigit7 u i = if i = j then getDigit7 u j else 0 := by
    intro i _
    by_cases hij : i = j
    · subst hij
      unfold getDigit7
      rw [Nat.div_self (Nat.pow_pos (by omega))]
      simp
    · have hzero : getDigit7 (7 ^ j) i = 0 := by
        unfold getDigit7
        by_cases hlt : i < j
        · have hsplit : 7 ^ j = 7 * 7 ^ (j - 1 - i) * 7 ^ i := by
            have he : j = 1 + (j - 1 - i) + i := by omega
            calc 7 ^ j = 7 ^ (1 + (j - 1 - i) + i) := congrArg (7 ^ ·) he
              _ = 7 ^ 1 * 7 ^ (j - 1 - i) * 7 ^ i := by rw [Nat.pow_add, Nat.pow_add]
              _ = 7 * 7 ^ (j - 1 - i) * 7 ^ i := by rw [Nat.pow_one]
          rw [hsplit, Nat.mul_div_cancel _ (Nat.pow_pos (by omega)), Nat.mul_mod_right]
        · have hgt : j < i := by omega
          have hpow : 7 ^ j < 7 ^ i := Nat.pow_lt_pow_right (by omega) hgt
          rw [Nat.div_eq_of_lt hpow]
      simp [hzero, hij]
  rw [natFinSum_congr n hterm, natFinSum_indicator (fun _ => getDigit7 u j) j n hj]
  unfold getDigit7
  exact Nat.mod_mod _ _

/-- General nonvacuity witness for `lovett_arank_le_prank_f7`: for every `n <= r + s + t`,
    the nonzero diagonal 3-tensor `diagTensor3` satisfies both the additivity hypothesis
    `hD_lin_y` and the partition-rank decomposition hypothesis `hdecomp`. -/
theorem nonvacuity_lovett_arank_le_prank_f7 (n r s t : Nat) (hle : n <= r + s + t) :
    ∃ (ax by_ cz : Nat → Nat) (D : Nat → Nat → Nat → Nat),
      (∀ x j y1 y2, D j x (f7Sub n y1 y2) % 7 = (D j x y1 + 6 * D j x y2) % 7) ∧
      (∀ x y z, x < 7 ^ n → y < 7 ^ n → z < 7 ^ n →
        linMapTuple7 n r ax x = 0 → linMapTuple7 n s by_ y = 0 →
        trilin7 n diagTensor3 x y z = natFinSum (fun j => D j x y * f7Dot n (cz j) z) t % 7) := by
  let ax : Nat → Nat := fun j => if j < n then 7 ^ j else 0
  let by_ : Nat → Nat := fun j => if r + j < n then 7 ^ (r + j) else 0
  let cz : Nat → Nat := fun j => if r + s + j < n then 7 ^ (r + s + j) else 0
  let D : Nat → Nat → Nat → Nat := fun j x y =>
    if r + s + j < n then getDigit7 x (r + s + j) * getDigit7 y (r + s + j) else 0
  have hneg_dig : ∀ k y i, i < k → getDigit7 (f7Neg k y) i = (7 - getDigit7 y i) % 7 := by
    intro k
    induction k with
    | zero =>
      intro _ _ hi
      omega
    | succ q ih =>
      intro y i hi
      cases i with
      | zero =>
        simp only [getDigit7, Nat.pow_zero, Nat.div_one, f7Neg]
        omega
      | succ p =>
        have hs : ∀ z, getDigit7 z (p + 1) = getDigit7 (z / 7) p := fun z => by
          unfold getDigit7
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hs (f7Neg (q + 1) y), hs y]
        simp only [f7Neg]
        have hd : ((7 - y % 7) % 7 + 7 * f7Neg q (y / 7)) / 7 = f7Neg q (y / 7) := by omega
        rw [hd]
        exact ih (y / 7) p (by omega)
  have hsub_dig : ∀ y1 y2 i, i < n →
      getDigit7 (f7Sub n y1 y2) i = (getDigit7 y1 i + 6 * getDigit7 y2 i) % 7 := by
    intro y1 y2 i hi
    unfold f7Sub
    rw [getDigit7_f7Add n y1 (f7Neg n y2) i hi, hneg_dig n y2 i hi]
    have h1 : getDigit7 y1 i < 7 := Nat.mod_lt _ (by omega)
    have h2 : getDigit7 y2 i < 7 := Nat.mod_lt _ (by omega)
    omega
  have hsum_split : ∀ (F : Nat → Nat) a b,
      natFinSum F (a + b) = natFinSum F a + natFinSum (fun j => F (a + j)) b := by
    intro F a b
    induction b with
    | zero => simp [natFinSum]
    | succ q ih =>
      have ha : a + (q + 1) = (a + q) + 1 := by omega
      rw [ha]
      simp only [natFinSum]
      rw [ih]
      omega
  refine ⟨ax, by_, cz, D, ?_, ?_⟩
  · intro x j y1 y2
    dsimp only [D]
    by_cases hlt : r + s + j < n
    · simp only [hlt, ite_true]
      rw [hsub_dig y1 y2 (r + s + j) hlt]
      rw [Nat.mul_mod (getDigit7 x (r + s + j)), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      grind
    · simp [hlt]
  · intro x y z _ _ _ hVx hVy
    have hVx_dig : ∀ i, i < r → i < n → getDigit7 x i = 0 := by
      intro i hir hin
      have h0 := (encodeBase7_eq_zero_iff (fun j => f7Dot n (ax j) x) r).mp hVx i hir
      dsimp only [ax] at h0
      simp only [hin, ite_true] at h0
      rw [f7Dot_pow7_left n i x hin] at h0
      have hlt7 : getDigit7 x i < 7 := Nat.mod_lt _ (by omega)
      omega
    have hVy_dig : ∀ i, r <= i → i < r + s → i < n → getDigit7 y i = 0 := by
      intro i hri hiss hin
      have hj : i - r < s := by omega
      have h0 := (encodeBase7_eq_zero_iff (fun j => f7Dot n (by_ j) y) s).mp hVy (i - r) hj
      have hadd : r + (i - r) = i := by omega
      dsimp only [by_] at h0
      rw [hadd] at h0
      simp only [hin, ite_true] at h0
      rw [f7Dot_pow7_left n i y hin] at h0
      have hlt7 : getDigit7 y i < 7 := Nat.mod_lt _ (by omega)
      omega
    let F : Nat → Nat := fun k => getDigit7 x k * getDigit7 y k * getDigit7 z k
    have htr : trilin7 n diagTensor3 x y z = natFinSum F n % 7 := by
      rw [trilin7_eq_f7Dot_sliceVecZ, f7Dot_eq_natFinSum]
      apply natFinSum_mod7_congr n
      intro k hk
      unfold sliceVecZ
      rw [getDigit7_encodeBase7 (sliceCoordZ n diagTensor3 x y) n k hk,
          diagTensor3_sliceCoordZ n x y k hk]
      dsimp only [F]
      rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hF_zero : ∀ k, k < n → k < r + s → F k = 0 := by
      intro k hkn hkrs
      dsimp only [F]
      by_cases hkr : k < r
      · rw [hVx_dig k hkr hkn]
        simp
      · rw [hVy_dig k (by omega) hkrs hkn]
        simp
    have hG_eq : natFinSum (fun j => D j x y * f7Dot n (cz j) z) t =
                 natFinSum (fun j => if r + s + j < n then F (r + s + j) else 0) t := by
      apply natFinSum_congr t
      intro j _
      dsimp only [D, cz, F]
      by_cases hlt : r + s + j < n
      · simp only [hlt, ite_true]
        rw [f7Dot_pow7_left n (r + s + j) z hlt]
      · simp [hlt]
    rw [htr, hG_eq]
    congr 1
    by_cases hnrs : n <= r + s
    · have hl : natFinSum F n = 0 := by
        calc natFinSum F n = natFinSum (fun _ => 0) n :=
              natFinSum_congr n (fun k hk => hF_zero k hk (by omega))
          _ = 0 := natFinSum_zero n
      have hr : natFinSum (fun j => if r + s + j < n then F (r + s + j) else 0) t = 0 := by
        calc natFinSum (fun j => if r + s + j < n then F (r + s + j) else 0) t
            = natFinSum (fun _ => 0) t := natFinSum_congr t (fun j _ => by
                have hnot : ¬(r + s + j < n) := by omega
                simp [hnot])
          _ = 0 := natFinSum_zero t
      rw [hl, hr]
    · let m := n - (r + s)
      have hn_eq : n = (r + s) + m := by omega
      have ht_eq : t = m + (t - m) := by omega
      have hL : natFinSum F n = natFinSum (fun j => F (r + s + j)) m := by
        rw [hn_eq, hsum_split F (r + s) m]
        have hz : natFinSum F (r + s) = 0 := by
          calc natFinSum F (r + s) = natFinSum (fun _ => 0) (r + s) :=
                natFinSum_congr (r + s) (fun k hk => hF_zero k (by omega) hk)
            _ = 0 := natFinSum_zero (r + s)
        rw [hz, Nat.zero_add]
      have hR : natFinSum (fun j => if r + s + j < n then F (r + s + j) else 0) t =
                natFinSum (fun j => F (r + s + j)) m := by
        rw [ht_eq, hsum_split (fun j => if r + s + j < n then F (r + s + j) else 0) m (t - m)]
        have h1 : natFinSum (fun j => if r + s + j < n then F (r + s + j) else 0) m =
                  natFinSum (fun j => F (r + s + j)) m :=
          natFinSum_congr m (fun j hj => by
            have hlt : r + s + j < n := by omega
            simp [hlt])
        have h2 : natFinSum (fun j => if r + s + (m + j) < n then F (r + s + (m + j)) else 0) (t - m) = 0 := by
          calc natFinSum (fun j => if r + s + (m + j) < n then F (r + s + (m + j)) else 0) (t - m)
              = natFinSum (fun _ => 0) (t - m) := natFinSum_congr (t - m) (fun j _ => by
                  have hnot : ¬(r + s + (m + j) < n) := by omega
                  simp [hnot])
            _ = 0 := natFinSum_zero (t - m)
        rw [h1, h2, Nat.add_zero]
      rw [hL, hR]

/-- Direct Lovett + diagonal-bias corollary: any `(r, s, t)` partition-rank decomposition of
    `diagTensor3` in dimension `n` satisfies `7^(2*n) <= 7^(r+s+t) * 13^n`, and hence
    `2 * n < 3 * (r + s + t)` for all `n >= 1` (since `13^3 = 2197 < 2401 = 7^4`). -/
theorem diagCubic3_prank_lb (n r s t : Nat)
    (ax by_ cz : Nat → Nat) (D : Nat → Nat → Nat → Nat)
    (hD_lin_y : ∀ x j y1 y2, D j x (f7Sub n y1 y2) % 7 = (D j x y1 + 6 * D j x y2) % 7)
    (hdecomp : ∀ x y z, x < 7 ^ n → y < 7 ^ n → z < 7 ^ n →
      linMapTuple7 n r ax x = 0 → linMapTuple7 n s by_ y = 0 →
      trilin7 n diagTensor3 x y z = natFinSum (fun j => D j x y * f7Dot n (cz j) z) t % 7) :
    7 ^ (2 * n) <= 7 ^ (r + s + t) * 13 ^ n ∧ (1 <= n → 2 * n < 3 * (r + s + t)) := by
  have h1 := lovett_arank_le_prank_f7 n r s t diagTensor3 ax by_ cz D hD_lin_y hdecomp
  rw [diagCubic3_zeroSlices_eq_13_pow n] at h1
  refine ⟨h1, ?_⟩
  intro hn
  have hcube : (7 ^ (2 * n)) ^ 3 <= (7 ^ (r + s + t) * 13 ^ n) ^ 3 := by
    have h2 := Nat.mul_le_mul h1 h1
    have h3 := Nat.mul_le_mul h2 h1
    simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h3
  have hpow_mul : ∀ a b c : Nat, (a ^ b) ^ c = a ^ (b * c) := fun a b c => (Nat.pow_mul a b c).symm
  have hmul_pow : ∀ a b c : Nat, (a * b) ^ c = a ^ c * b ^ c := Nat.mul_pow
  rw [hpow_mul, hmul_pow, hpow_mul, hpow_mul] at hcube
  have hpow_lt : ∀ a b k : Nat, a < b → 1 <= k → a ^ k < b ^ k := by
    intro a b k hab hk
    induction k with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ p =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hq := ih (by omega)
        have hbpos : 0 < b := by omega
        have h1' : a ^ (p + 1) * a <= b ^ (p + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt hq)
        have h2' : b ^ (p + 1) * a < b ^ (p + 1) * b :=
          Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos hbpos)
        exact Nat.lt_of_le_of_lt h1' h2'
  have h13_lt : (13 ^ 3) ^ n < (7 ^ 4) ^ n := hpow_lt (13 ^ 3) (7 ^ 4) n (by decide) hn
  have h13_re : 13 ^ (n * 3) = (13 ^ 3) ^ n := by
    rw [hpow_mul]
    congr 1
    omega
  have h74_re : (7 ^ 4) ^ n = 7 ^ (4 * n) := hpow_mul 7 4 n
  rw [h13_re] at hcube
  rw [h74_re] at h13_lt
  have hstrict : 7 ^ (2 * n * 3) < 7 ^ ((r + s + t) * 3) * 7 ^ (4 * n) :=
    Nat.lt_of_le_of_lt hcube (Nat.mul_lt_mul_of_pos_left h13_lt (Nat.pow_pos (by omega)))
  rw [← Nat.pow_add] at hstrict
  have hexp : 2 * n * 3 < (r + s + t) * 3 + 4 * n := by
    by_cases hlt : 2 * n * 3 < (r + s + t) * 3 + 4 * n
    · exact hlt
    · exfalso
      have hge : (r + s + t) * 3 + 4 * n <= 2 * n * 3 := by omega
      have hpow_le : 7 ^ ((r + s + t) * 3 + 4 * n) <= 7 ^ (2 * n * 3) :=
        Nat.pow_le_pow_right (by omega) hge
      omega
  omega

end Erdos142.F7Symm3TensorAnalyticRank
