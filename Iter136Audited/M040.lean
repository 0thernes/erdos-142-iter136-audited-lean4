set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M040 — Exact `F_7^n` Quadratic & Cubic Symmetry Surjectivity, `U^3`/`U^4` Phase Invariance & Linear-to-Quadratic Inverse

- **Original atlas filename:** `F7_LinearitySymmetry_Zeta7.lean`
- **Namespace:** `Erdos142.F7LinearCubicSymmetry`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** Forensic audit found **zero mathematical defects** in
any of the 98 original theorem statements (notably, unlike the earlier `F_5^n` draft
M031, M040 already stated `f7_corrC7_hat` with the exact negated frequency `f7Neg n gam`).
The unedited draft extract failed Lean 4.36.0 Core compilation solely due to proof-script
and API-drift issues (`Cyc7.conj_conj` closing early under `simp`, rewrite ordering in
`Cyc7.galoisNorm_mul_conj_eq_sq`, single-line `;` tactics parsed inside `by omega` /
`by_cases` / `split` across `zetaPow_conj`, `intFinSum_base7_split`, `intFinSum_f7Neg_eq`,
`c7FinSum_indicator`, `c7FinSum_base7_split`, `c7FinSum_f7Add_eq`, `chi7_sum_single`,
`f7_inversion`, and `int_weighted_max_exists`, zero-case rewrites in `natFinSum_swap` and
`c7FinSum_swap`, nonlinear mod-7 arithmetic in `f7Dot_add_right`, `f7Dot_neg_right`, and
`matVec7Aux_lt`, over-eager unfolding in `f7Dot_eq_natFinSum`, unreduced ground mod-7
terms in `intFinSum_f7Neg_eq`, an unused `simp` argument in `Cyc7.zetaPow_mod`, Lean 4.36.0's `Int.ofNat_pos` rename
to `Int.natCast_pos`, and an extra `intFinSum_congr` step in the draft proof script of
`f7_U4_mul_cubicChi_eq` where `U4_c7` unfolds to three outer shift sums plus `corrC7`
whose constant cubic 3rd-derivative phase cancels immediately via
`Cyc7.galoisNorm_mul_zetaPow`). All 98 original theorems are
proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied
by two general all-dimension nonvacuity theorems
(`nonvacuity_f7_linear_symm_to_quadratic_correlation` and
`nonvacuity_cubicChi7_deriv3_of_symm`).

**Exact formal boundary:** This module unconditionally machine-checks, for all `n : Nat`
and arbitrary `f : Nat → Int`, `g : Nat → Cyc7`, matrices `M, U, S : Nat → Nat → Nat`,
and 3-tensors `T : Nat → Nat → Nat → Nat`:
(1) exact `Z[ζ_7]` cyclotomic ring, conjugation, trace, and Galois-norm identities,
including `galoisNorm (u * u) <= galoisNorm u * galoisNorm u`;
(2) base-7 `F_7^n` vector/matrix adjointness, characteristic-7 quadratic symmetry
surjectivity (`2 * 4 ≡ 1 mod 7`, `matSym7 (matScale4 S) = S` with arbitrary diagonal),
exact `U^3` quadratic-phase invariance, Fourier inversion, Galois-norm Parseval, the
exact negated-frequency autocorrelation transform `f7_corrC7_hat`, the `U^2 = ℓ^4`
identity, and the linear-symmetry-to-quadratic-correlation lift
`matSpecSum7 n f S <= 3 * galoisNorm (hat7 n g gam) * L2_f7 n f` whenever `S` is
symmetric mod 7 and `0 < L2_f7 n f`; and
(3) exact trilinear 3-tensor calculus over `F_7^n`, the exact 3rd-derivative constant
formula for `cubicChi7 n T`, characteristic-7 cubic symmetry surjectivity
(`3! * 6 ≡ 1 mod 7`, zero non-classical cubic diagonal obstruction), and exact `U^4`
cubic-phase invariance `U4_c7 n (g * cubicChi7 n T) = U4_c7 n g`.
These are classical high-characteristic Gowers/Green-Tao/Bergelson-Tao-Ziegler algebraic
phase-invariance and symmetry-integration steps formulated over `Z[ζ_7]`; additive
combinatorics (BSG/Freiman-Ruzsa), full `U^3`/`U^4` inverse theorems, 5-AP counting
bounds, and asymptotic bounds for `r_k(N)` are outside this module's scope.
-/

namespace Erdos142.F7LinearCubicSymmetry

/-! ### Part 1: Exact 7th Cyclotomic Ring `Z[ζ_7]` & Finite Sums -/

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

def conj (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a1, -u.a1, u.a5 - u.a1, u.a4 - u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

def galois2 (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a3, u.a4 - u.a3, u.a1 - u.a3, u.a5 - u.a3, u.a2 - u.a3, -u.a3⟩

def tr (u : Cyc7) : Int := 6 * u.a0 - u.a1 - u.a2 - u.a3 - u.a4 - u.a5

def galoisNorm (u : Cyc7) : Int :=
  let p := mul u (conj u)
  3 * p.a0 - p.a2 - p.a3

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

theorem mul_one (u : Cyc7) : mul u one = u := by
  cases u
  simp [mul, one]

theorem one_mul (u : Cyc7) : mul one u = u := by
  cases u
  simp [mul, one]

theorem mul_comm (u v : Cyc7) : mul u v = mul v u := by
  cases u
  cases v
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc7) : mul (mul u v) w = mul u (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc7) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc7) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc7) : conj (add u v) = add (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc7) : conj (conj u) = u := by
  cases u
  simp [conj]

theorem tr_add (u v : Cyc7) : tr (add u v) = tr u + tr v := by
  cases u
  cases v
  simp [tr, add]
  omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc7) : tr (mul u (conj u)) = 2 * galoisNorm u := by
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
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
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
      unfold galoisNorm mul conj
      dsimp only
      grind
    omega

theorem galoisNorm_mul_conj_eq_sq (u : Cyc7) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj]
    rw [mul_assoc u (conj u), ← mul_assoc (conj u) (conj u) u, mul_comm (mul (conj u) (conj u)) u, ← mul_assoc]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc7) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = 2 * galoisNorm (mul u (galois2 u)) := by
    cases u
    unfold galoisNorm mul conj galois2
    dsimp only
    grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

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

theorem zetaPow_add_fin : ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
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

theorem galoisNorm_mul_zetaPow (r : Nat) (u : Cyc7) : galoisNorm (mul (zetaPow r) u) = galoisNorm u := by
  unfold galoisNorm
  have h1 : mul (mul (zetaPow r) u) (conj (mul (zetaPow r) u)) = mul u (conj u) := by
    rw [conj_mul, mul_assoc, mul_comm u, mul_assoc, ← mul_assoc (zetaPow r) (conj (zetaPow r)),
        zetaPow_mul_conj, one_mul, mul_comm (conj u)]
  rw [h1]

end Cyc7

/-! ### Part 2: `F_7^n` Vector Arithmetic, Exact Matrix Algebra & Quadratic Symmetry Surjectivity -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

private theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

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

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k,
        natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_mod7_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 7 = g i % 7) → natFinSum f k % 7 = natFinSum g k % 7
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [Nat.add_mod, natFinSum_mod7_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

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

def getDigit7 (x i : Nat) : Nat := (x / 7 ^ i) % 7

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

theorem f7Dot_comm : ∀ n a x, f7Dot n a x = f7Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_comm n (a / 7) (x / 7), Nat.mul_comm (a % 7) (x % 7)]

private theorem mod7_add_dot_step (u v w d1 d2 : Nat) :
    (u * ((v + w) % 7) + (d1 + d2) % 7) % 7 = ((u * v + d1) % 7 + (u * w + d2) % 7) % 7 := by
  have h1 : (u * ((v + w) % 7) + (d1 + d2) % 7) % 7 = (u * (v + w) + (d1 + d2)) % 7 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((u * v + d1) % 7 + (u * w + d2) % 7) % 7 = (u * v + d1 + (u * w + d2)) % 7 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]
  have h3 : u * (v + w) + (d1 + d2) = u * v + d1 + (u * w + d2) := by
    rw [Nat.mul_add]
    omega
  rw [h3]

theorem f7Dot_add_right : ∀ n a x y, f7Dot n a (f7Add n x y) = (f7Dot n a x + f7Dot n a y) % 7
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f7Add, f7Dot]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hm, hd, f7Dot_add_right n (a / 7) (x / 7) (y / 7)]
    exact mod7_add_dot_step (a % 7) (x % 7) (y % 7) (f7Dot n (a / 7) (x / 7)) (f7Dot n (a / 7) (y / 7))

private theorem mod7_neg_dot_step (u v d : Nat) (hv : v < 7) :
    (u * ((7 - v) % 7) + (6 * d) % 7) % 7 = (6 * ((u * v + d) % 7)) % 7 := by
  have hsub : (7 - v) % 7 = (6 * v) % 7 := by omega
  rw [hsub]
  have h1 : (u * ((6 * v) % 7) + (6 * d) % 7) % 7 = (u * (6 * v) + 6 * d) % 7 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (6 * ((u * v + d) % 7)) % 7 = (6 * (u * v + d)) % 7 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, h2]
  have h3 : u * (6 * v) + 6 * d = 6 * (u * v + d) := by
    rw [Nat.mul_add]
    have hcomm : u * (6 * v) = 6 * (u * v) := by
      rw [← Nat.mul_assoc, Nat.mul_comm u 6, Nat.mul_assoc]
    omega
  rw [h3]

theorem f7Dot_neg_right : ∀ n a x, f7Dot n a (f7Neg n x) = (6 * f7Dot n a x) % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Neg, f7Dot]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Dot_neg_right n (a / 7) (x / 7)]
    exact mod7_neg_dot_step (a % 7) (x % 7) (f7Dot n (a / 7) (x / 7)) (Nat.mod_lt x (by omega))

theorem chi7_comm (n a x : Nat) : chi7 n a x = chi7 n x a := by
  unfold chi7
  rw [f7Dot_comm]

theorem chi7_add_right (n a x y : Nat) : chi7 n a (f7Add n x y) = Cyc7.mul (chi7 n a x) (chi7 n a y) := by
  unfold chi7
  rw [f7Dot_add_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]

theorem chi7_add_left (n a b x : Nat) : chi7 n (f7Add n a b) x = Cyc7.mul (chi7 n a x) (chi7 n b x) := by
  rw [chi7_comm, chi7_add_right, chi7_comm n x a, chi7_comm n x b]

theorem chi7_conj (n a x : Nat) : Cyc7.conj (chi7 n a x) = chi7 n a (f7Neg n x) := by
  unfold chi7
  rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]

theorem chi7_sub_left (n a b x : Nat) : chi7 n (f7Sub n a b) x = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n b x)) := by
  rw [chi7_comm, chi7_comm n a x, chi7_comm n b x, f7Sub, chi7_add_right, chi7_conj]

theorem chi7_mul_conj (n a x : Nat) : Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n a x)) = Cyc7.one :=
  Cyc7.zetaPow_mul_conj (f7Dot n a x)

theorem getDigit7_f7Add : ∀ n x y i, i < n → getDigit7 (f7Add n x y) i = (getDigit7 x i + getDigit7 y i) % 7
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, y, 0, _ => by
    simp only [getDigit7, Nat.pow_zero, Nat.div_one, f7Add]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    exact hm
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

theorem f7Dot_eq_natFinSum : ∀ n a x, f7Dot n a x = natFinSum (fun i => getDigit7 a i * getDigit7 x i) n % 7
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

def dotRow7 (M : Nat → Nat → Nat) (x i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (dotRow7 M x i k + M i k * getDigit7 x k) % 7

def matVec7Aux (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => matVec7Aux n M x k + dotRow7 M x k n * 7 ^ k

def matVec7 (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : Nat := matVec7Aux n M x n

def matTrans7 (M : Nat → Nat → Nat) (i j : Nat) : Nat := M j i

def matSym7 (M : Nat → Nat → Nat) (i j : Nat) : Nat := (M i j + M j i) % 7

def matScale4 (M : Nat → Nat → Nat) (i j : Nat) : Nat := (4 * M i j) % 7

theorem dotRow7_lt7 (M : Nat → Nat → Nat) (x i : Nat) : ∀ k, dotRow7 M x i k < 7
  | 0 => by simp [dotRow7]
  | k + 1 => by
    simp only [dotRow7]
    exact Nat.mod_lt _ (by omega)

theorem dotRow7_eq_natFinSum (M : Nat → Nat → Nat) (x i : Nat) :
    ∀ k, dotRow7 M x i k = natFinSum (fun j => M i j * getDigit7 x j) k % 7
  | 0 => rfl
  | k + 1 => by
    simp only [dotRow7, natFinSum]
    rw [dotRow7_eq_natFinSum M x i k, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem matVec7Aux_lt (n : Nat) (M : Nat → Nat → Nat) (x : Nat) : ∀ k, matVec7Aux n M x k < 7 ^ k
  | 0 => by simp [matVec7Aux]
  | k + 1 => by
    simp only [matVec7Aux, Nat.pow_succ]
    have h1 := matVec7Aux_lt n M x k
    have h2 := dotRow7_lt7 M x k n
    have h3 : dotRow7 M x k n * 7 ^ k <= 6 * 7 ^ k := Nat.mul_le_mul_right (7 ^ k) (by omega)
    omega

theorem getDigit7_matVec7Aux (n : Nat) (M : Nat → Nat → Nat) (x : Nat) :
    ∀ k i, i < k → getDigit7 (matVec7Aux n M x k) i = dotRow7 M x i n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    simp only [matVec7Aux]
    by_cases heq : i = k
    · subst heq
      unfold getDigit7
      have hlt : matVec7Aux n M x i < 7 ^ i := matVec7Aux_lt n M x i
      have hdiv : (matVec7Aux n M x i + dotRow7 M x i n * 7 ^ i) / 7 ^ i = dotRow7 M x i n := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (dotRow7_lt7 M x i n)]
    · have ih := getDigit7_matVec7Aux n M x k i (by omega)
      unfold getDigit7 at ih ⊢
      have hsplit : 7 ^ k = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by
        have he : k = (k - 1 - i) + 1 + i := by omega
        calc 7 ^ k = 7 ^ ((k - 1 - i) + 1 + i) := by rw [← he]
          _ = 7 ^ (k - 1 - i) * 7 ^ 1 * 7 ^ i := by rw [Nat.pow_add, Nat.pow_add]
          _ = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by rw [Nat.pow_one]; grind
      have hdiv : (matVec7Aux n M x k + dotRow7 M x k n * 7 ^ k) / 7 ^ i =
                  matVec7Aux n M x k / 7 ^ i + 7 * (dotRow7 M x k n * 7 ^ (k - 1 - i)) := by
        have hm : dotRow7 M x k n * 7 ^ k = (7 * (dotRow7 M x k n * 7 ^ (k - 1 - i))) * 7 ^ i := by
          rw [hsplit]
          grind
        rw [hm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih

private theorem mod7_mul3_left (a b c : Nat) : (a % 7 * b * c) % 7 = (a * b * c) % 7 := by
  have h1 : (a % 7 * b) % 7 = (a * b) % 7 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod, h1, ← Nat.mul_mod]

theorem f7Dot_matVec7_eq_sum2 (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    f7Dot n (matVec7 n M x) y =
      natFinSum (fun i => natFinSum (fun j => M i j * getDigit7 x j * getDigit7 y i) n) n % 7 := by
  rw [f7Dot_eq_natFinSum]
  apply natFinSum_mod7_congr n
  intro i hi
  unfold matVec7
  rw [getDigit7_matVec7Aux n M x n i hi, dotRow7_eq_natFinSum, Nat.mul_mod, Nat.mod_mod,
      ← Nat.mul_mod, ← natFinSum_mul_right]

theorem f7Dot_matVec7_adj (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    f7Dot n (matVec7 n M x) y = f7Dot n x (matVec7 n (matTrans7 M) y) := by
  rw [f7Dot_matVec7_eq_sum2, f7Dot_comm n x (matVec7 n (matTrans7 M) y),
      f7Dot_matVec7_eq_sum2, natFinSum_swap]
  congr 1
  apply natFinSum_congr n
  intro j _
  apply natFinSum_congr n
  intro i _
  unfold matTrans7
  grind

theorem chi7_matVec7_adj (n : Nat) (M : Nat → Nat → Nat) (x y : Nat) :
    chi7 n (matVec7 n M x) y = chi7 n x (matVec7 n (matTrans7 M) y) := by
  unfold chi7
  rw [f7Dot_matVec7_adj]

theorem chi7_matVec7_add (n : Nat) (M : Nat → Nat → Nat) (x h y : Nat) :
    chi7 n (matVec7 n M (f7Add n x h)) y = Cyc7.mul (chi7 n (matVec7 n M x) y) (chi7 n (matVec7 n M h) y) := by
  rw [chi7_matVec7_adj, chi7_add_left, ← chi7_matVec7_adj, ← chi7_matVec7_adj]

theorem chi7_matSym7 (n : Nat) (U : Nat → Nat → Nat) (h x : Nat) :
    chi7 n (matVec7 n (matSym7 U) h) x = Cyc7.mul (chi7 n (matVec7 n U h) x) (chi7 n (matVec7 n U x) h) := by
  unfold chi7
  rw [← Cyc7.zetaPow_add, ← Cyc7.zetaPow_mod (f7Dot n (matVec7 n U h) x + f7Dot n (matVec7 n U x) h)]
  congr 1
  rw [f7Dot_matVec7_eq_sum2, f7Dot_matVec7_eq_sum2, f7Dot_matVec7_adj n U x h,
      f7Dot_comm n x (matVec7 n (matTrans7 U) h), f7Dot_matVec7_eq_sum2,
      Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro i _
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro j _
  unfold matSym7 matTrans7
  rw [mod7_mul3_left]
  congr 1
  grind

def quadChi7 (n : Nat) (U : Nat → Nat → Nat) (x : Nat) : Cyc7 := chi7 n (matVec7 n U x) x

theorem quadChi7_mul_conj (n : Nat) (U : Nat → Nat → Nat) (x : Nat) :
    Cyc7.mul (quadChi7 n U x) (Cyc7.conj (quadChi7 n U x)) = Cyc7.one :=
  chi7_mul_conj n _ _

theorem quadChi7_deriv (n : Nat) (U : Nat → Nat → Nat) (x h : Nat) :
    Cyc7.mul (quadChi7 n U (f7Add n x h)) (Cyc7.conj (quadChi7 n U x)) =
      Cyc7.mul (quadChi7 n U h) (chi7 n (matVec7 n (matSym7 U) h) x) := by
  unfold quadChi7
  rw [chi7_matVec7_add, chi7_add_right, chi7_add_right, chi7_matSym7]
  let A := chi7 n (matVec7 n U x) x
  let B := chi7 n (matVec7 n U x) h
  let C := chi7 n (matVec7 n U h) x
  let D := chi7 n (matVec7 n U h) h
  have hAA : Cyc7.mul A (Cyc7.conj A) = Cyc7.one := chi7_mul_conj n _ _
  show Cyc7.mul (Cyc7.mul (Cyc7.mul A B) (Cyc7.mul C D)) (Cyc7.conj A) = Cyc7.mul D (Cyc7.mul C B)
  rw [Cyc7.mul_assoc (Cyc7.mul A B), Cyc7.mul_comm (Cyc7.mul C D), ← Cyc7.mul_assoc (Cyc7.mul A B),
      Cyc7.mul_assoc A B, Cyc7.mul_comm B (Cyc7.conj A), ← Cyc7.mul_assoc A (Cyc7.conj A),
      hAA, Cyc7.one_mul, Cyc7.mul_comm B, Cyc7.mul_assoc C D B, Cyc7.mul_comm D B,
      ← Cyc7.mul_assoc C B D, Cyc7.mul_comm]

/-- **CHARACTERISTIC-7 QUADRATIC SYMMETRY SURJECTIVITY (`2 * 4 ≡ 1 mod 7`, ZERO DIAGONAL OBSTRUCTION!)**: -/
theorem chi7_matSym7_scale4_of_symm (n : Nat) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 7 = S j i % 7) (h x : Nat) :
    chi7 n (matVec7 n (matSym7 (matScale4 S)) h) x = chi7 n (matVec7 n S h) x := by
  unfold chi7
  congr 1
  rw [f7Dot_matVec7_eq_sum2, f7Dot_matVec7_eq_sum2]
  apply natFinSum_mod7_congr n
  intro i _
  apply natFinSum_mod7_congr n
  intro j _
  unfold matSym7 matScale4
  have h1 : ((4 * S i j) % 7 + (4 * S j i) % 7) % 7 = S i j % 7 := by
    have hs := hsym i j
    omega
  rw [h1, mod7_mul3_left]

theorem quadChi7_deriv_of_symm (n : Nat) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 7 = S j i % 7) (x h : Nat) :
    Cyc7.mul (quadChi7 n (matScale4 S) (f7Add n x h)) (Cyc7.conj (quadChi7 n (matScale4 S) x)) =
      Cyc7.mul (quadChi7 n (matScale4 S) h) (chi7 n (matVec7 n S h) x) := by
  rw [quadChi7_deriv, chi7_matSym7_scale4_of_symm n S hsym]

/-! ### Part 3: `Cyc7` Harmonic Analysis, `U^3` Quadratic Invariance & Linear-to-Quadratic Inverse -/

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

theorem intFinSum_f7Neg_eq :
    ∀ n (f : Nat → Int), intFinSum (fun x => f (f7Neg n x)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f => by simp [intFinSum, f7Neg]
  | n + 1, f => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, intFinSum_base7_split, intFinSum_base7_split]
    have hin : ∀ r, r < 7 →
        intFinSum (fun q => f (f7Neg (n + 1) (r + 7 * q))) (7 ^ n) =
        intFinSum (fun q => f ((7 - r) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 7 ^ n → f (f7Neg (n + 1) (r + 7 * q)) = f ((7 - r) % 7 + 7 * f7Neg n q) := by
        intro q _
        simp only [f7Neg]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (7 ^ n) hc]
      exact intFinSum_f7Neg_eq n (fun q => f ((7 - r) % 7 + 7 * q))
    rw [intFinSum_congr 7 hin]
    simp only [intFinSum]
    have hr0 : (7 - 0) % 7 = 0 := rfl
    have hr1 : (7 - 1) % 7 = 6 := rfl
    have hr2 : (7 - 2) % 7 = 5 := rfl
    have hr3 : (7 - 3) % 7 = 4 := rfl
    have hr4 : (7 - 4) % 7 = 3 := rfl
    have hr5 : (7 - 5) % 7 = 2 := rfl
    have hr6 : (7 - 6) % 7 = 1 := rfl
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]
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
    cases c7FinSum f k
    cases c7FinSum g k
    cases f k
    cases g k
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

theorem c7FinSum_conj (f : Nat → Cyc7) :
    ∀ k, Cyc7.conj (c7FinSum f k) = c7FinSum (fun i => Cyc7.conj (f i)) k
  | 0 => by simp [c7FinSum, Cyc7.conj, Cyc7.zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [Cyc7.conj_add, c7FinSum_conj f k]

theorem c7FinSum_tr (f : Nat → Cyc7) :
    ∀ k, Cyc7.tr (c7FinSum f k) = intFinSum (fun i => Cyc7.tr (f i)) k
  | 0 => by simp [c7FinSum, intFinSum, Cyc7.tr, Cyc7.zero]
  | k + 1 => by
    simp only [c7FinSum, intFinSum, Cyc7.tr_add, c7FinSum_tr f k]

theorem c7FinSum_swap (F : Nat → Nat → Cyc7) :
    ∀ m k, c7FinSum (fun i => c7FinSum (fun j => F i j) k) m =
           c7FinSum (fun j => c7FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c7FinSum]
    rw [c7FinSum_zero]
  | m + 1, k => by
    simp only [c7FinSum]
    rw [c7FinSum_swap F m k,
        c7FinSum_add (fun j => c7FinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem c7FinSum_f7Add_eq :
    ∀ n (f : Nat → Cyc7) (t : Nat), c7FinSum (fun x => f (f7Add n x t)) (7 ^ n) = c7FinSum f (7 ^ n)
  | 0, f, t => by simp [c7FinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h7, c7FinSum_base7_split, c7FinSum_base7_split]
    have hin : ∀ r, r < 7 →
        c7FinSum (fun q => f (f7Add (n + 1) (r + 7 * q) t)) (7 ^ n) =
        c7FinSum (fun q => f ((r + t % 7) % 7 + 7 * q)) (7 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 7 ^ n →
          f (f7Add (n + 1) (r + 7 * q) t) = f ((r + t % 7) % 7 + 7 * f7Add n q (t / 7)) := by
        intro q _
        simp only [f7Add]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd]
      rw [c7FinSum_congr (7 ^ n) hc]
      exact c7FinSum_f7Add_eq n (fun q => f ((r + t % 7) % 7 + 7 * q)) (t / 7)
    rw [c7FinSum_congr 7 hin]
    let S : Nat → Cyc7 := fun r => c7FinSum (fun q => f (r + 7 * q)) (7 ^ n)
    have ht : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    change c7FinSum (fun r => S ((r + t % 7) % 7)) 7 = c7FinSum S 7
    match ht with
    | Or.inl h0 =>
      simp only [h0, c7FinSum]
    | Or.inr (Or.inl h1) =>
      simp only [h1, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) =>
      simp only [h4, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) =>
      simp only [h5, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) =>
      simp only [h6, c7FinSum, Cyc7.zero_add]
      cases S 0; cases S 1; cases S 2; cases S 3; cases S 4; cases S 5; cases S 6
      simp [Cyc7.add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem chi7_sum_single_1d :
    ∀ d : Fin 7, c7FinSum (fun r => Cyc7.zetaPow (d.val * r)) 7 =
      if d.val = 0 then Cyc7.ofInt 7 else Cyc7.zero := by
  decide

theorem chi7_sum_single :
    ∀ n c, c < 7 ^ n →
      c7FinSum (fun x => chi7 n c x) (7 ^ n) = if c = 0 then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c7FinSum, chi7, f7Dot, Cyc7.zetaPow, Cyc7.ofInt, Cyc7.zero_add, Cyc7.one]
  | n + 1, c, hc => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by
      rw [Nat.pow_succ]
      omega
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
        simp only [hc0, ite_true, Cyc7.ofInt, Cyc7.mul]
        have hp : (7 : Int) * (7 ^ n : Int) = (7 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

theorem f7_orthogonality (n a b : Nat) (ha : a < 7 ^ n) (hb : b < 7 ^ n) :
    c7FinSum (fun x => Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n b x))) (7 ^ n) =
      if a = b then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero := by
  have hc : ∀ x, x < 7 ^ n →
      Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n b x)) = chi7 n (f7Sub n a b) x :=
    fun x _ => (chi7_sub_left n a b x).symm
  rw [c7FinSum_congr (7 ^ n) hc, chi7_sum_single n (f7Sub n a b) (f7Add_lt n _ _)]
  by_cases hab : a = b
  · have hz : f7Sub n a b = 0 := (f7Sub_eq_zero_iff n a b ha hb).mpr hab
    rw [hz]
    simp [hab]
  · have hnz : f7Sub n a b ≠ 0 := fun h0 => hab ((f7Sub_eq_zero_iff n a b ha hb).mp h0)
    simp [hab, hnz]

def hat7 (n : Nat) (g : Nat → Cyc7) (gam : Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.mul (g x) (chi7 n gam x)) (7 ^ n)

def hat7Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc7 :=
  hat7 n (fun x => Cyc7.ofInt (f x)) gam

def f7Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f7Add n x h)

def L2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (7 ^ n)

def derivC7 (n : Nat) (g : Nat → Cyc7) (h x : Nat) : Cyc7 :=
  Cyc7.mul (g x) (Cyc7.conj (g (f7Add n x h)))

def corrC7 (n : Nat) (g : Nat → Cyc7) (h : Nat) : Cyc7 :=
  c7FinSum (fun x => derivC7 n g h x) (7 ^ n)

def U2_c7 (n : Nat) (g : Nat → Cyc7) : Int :=
  intFinSum (fun h => Cyc7.galoisNorm (corrC7 n g h)) (7 ^ n)

def U3_c7 (n : Nat) (g : Nat → Cyc7) : Int :=
  intFinSum (fun h => U2_c7 n (derivC7 n g h)) (7 ^ n)

def U4_c7 (n : Nat) (g : Nat → Cyc7) : Int :=
  intFinSum (fun h => U3_c7 n (derivC7 n g h)) (7 ^ n)

private theorem cyc7_mul4_swap (a b c d : Cyc7) :
    Cyc7.mul (Cyc7.mul a b) (Cyc7.mul c d) = Cyc7.mul (Cyc7.mul a c) (Cyc7.mul b d) := by
  rw [Cyc7.mul_assoc, Cyc7.mul_comm b, Cyc7.mul_assoc, ← Cyc7.mul_assoc a c, Cyc7.mul_comm d b]

/-- Helper: `derivC7` distributes over pointwise multiplication in `Cyc7`. -/
theorem derivC7_mul (n : Nat) (g1 g2 : Nat → Cyc7) (h x : Nat) :
    derivC7 n (fun y => Cyc7.mul (g1 y) (g2 y)) h x = Cyc7.mul (derivC7 n g1 h x) (derivC7 n g2 h x) := by
  unfold derivC7
  rw [Cyc7.conj_mul]
  exact cyc7_mul4_swap (g1 x) (g2 x) (Cyc7.conj (g1 (f7Add n x h))) (Cyc7.conj (g2 (f7Add n x h)))

/-- **EXACT `U^3` QUADRATIC PHASE INVARIANCE ON `F_7^n` OVER `Z[ζ_7]`**: -/
theorem f7_U3_mul_quadChi_eq (n : Nat) (g : Nat → Cyc7) (U : Nat → Nat → Nat) :
    U3_c7 n (fun x => Cyc7.mul (g x) (quadChi7 n U x)) = U3_c7 n g := by
  unfold U3_c7 U2_c7
  apply intFinSum_congr (7 ^ n)
  intro h1 _
  apply intFinSum_congr (7 ^ n)
  intro h2 _
  have hcorr : corrC7 n (derivC7 n (fun x => Cyc7.mul (g x) (quadChi7 n U x)) h1) h2 =
               Cyc7.mul (chi7 n (matVec7 n (matSym7 U) h1) h2) (corrC7 n (derivC7 n g h1) h2) := by
    unfold corrC7
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro x _
    have hd_mul : derivC7 n (derivC7 n (fun y => Cyc7.mul (g y) (quadChi7 n U y)) h1) h2 x =
                  Cyc7.mul (derivC7 n (derivC7 n g h1) h2 x) (derivC7 n (derivC7 n (quadChi7 n U) h1) h2 x) := by
      have h1_eq : derivC7 n (fun y => Cyc7.mul (g y) (quadChi7 n U y)) h1 =
                   fun y => Cyc7.mul (derivC7 n g h1 y) (derivC7 n (quadChi7 n U) h1 y) :=
        funext (fun y => derivC7_mul n g (quadChi7 n U) h1 y)
      rw [h1_eq]
      exact derivC7_mul n _ _ h2 x
    rw [hd_mul, Cyc7.mul_comm]
    congr 1
    unfold derivC7
    have hd1 : Cyc7.mul (quadChi7 n U x) (Cyc7.conj (quadChi7 n U (f7Add n x h1))) =
               Cyc7.conj (Cyc7.mul (quadChi7 n U h1) (chi7 n (matVec7 n (matSym7 U) h1) x)) := by
      rw [← quadChi7_deriv n U x h1, Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
    have hd2 : Cyc7.conj (Cyc7.mul (quadChi7 n U (f7Add n x h2)) (Cyc7.conj (quadChi7 n U (f7Add n (f7Add n x h2) h1)))) =
               Cyc7.mul (quadChi7 n U h1) (chi7 n (matVec7 n (matSym7 U) h1) (f7Add n x h2)) := by
      rw [Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
      exact quadChi7_deriv n U (f7Add n x h2) h1
    rw [hd1, hd2, Cyc7.conj_mul, chi7_add_right]
    rw [cyc7_mul4_swap, Cyc7.mul_comm (Cyc7.conj (quadChi7 n U h1)), quadChi7_mul_conj, Cyc7.one_mul,
        ← Cyc7.mul_assoc, Cyc7.mul_comm (Cyc7.conj (chi7 n (matVec7 n (matSym7 U) h1) x)),
        chi7_mul_conj, Cyc7.one_mul]
  rw [hcorr]
  exact Cyc7.galoisNorm_mul_zetaPow _ _

theorem f7_inversion (n x : Nat) (g : Nat → Cyc7) (hx : x < 7 ^ n) :
    c7FinSum (fun gam => Cyc7.mul (hat7 n g gam) (Cyc7.conj (chi7 n gam x))) (7 ^ n) =
      Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (g x) := by
  unfold hat7
  have h1 : ∀ gam, gam < 7 ^ n →
      Cyc7.mul (c7FinSum (fun y => Cyc7.mul (g y) (chi7 n gam y)) (7 ^ n)) (Cyc7.conj (chi7 n gam x)) =
      c7FinSum (fun y => Cyc7.mul (g y) (Cyc7.mul (chi7 n y gam) (Cyc7.conj (chi7 n x gam)))) (7 ^ n) := by
    intro gam _
    rw [← c7FinSum_mul_right]
    apply c7FinSum_congr (7 ^ n)
    intro y _
    rw [chi7_comm n gam y, chi7_comm n gam x, Cyc7.mul_assoc]
  rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
  have h2 : ∀ y, y < 7 ^ n →
      c7FinSum (fun gam => Cyc7.mul (g y) (Cyc7.mul (chi7 n y gam) (Cyc7.conj (chi7 n x gam)))) (7 ^ n) =
      if y = x then Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (g y) else Cyc7.zero := by
    intro y hy
    rw [c7FinSum_mul_left, f7_orthogonality n y x hy hx]
    split
    · exact Cyc7.mul_comm _ _
    · exact Cyc7.mul_zero _
  rw [c7FinSum_congr (7 ^ n) h2,
      c7FinSum_indicator (fun y => Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (g y)) x (7 ^ n) hx]

theorem f7_parseval_c7 (n : Nat) (g : Nat → Cyc7) :
    intFinSum (fun gam => Cyc7.galoisNorm (hat7 n g gam)) (7 ^ n) =
      (7 ^ n : Int) * intFinSum (fun x => Cyc7.galoisNorm (g x)) (7 ^ n) := by
  have hpl : c7FinSum (fun gam => Cyc7.mul (hat7 n g gam) (Cyc7.conj (hat7 n g gam))) (7 ^ n) =
             Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (c7FinSum (fun x => Cyc7.mul (g x) (Cyc7.conj (g x))) (7 ^ n)) := by
    have h1 : ∀ gam, gam < 7 ^ n →
        Cyc7.mul (hat7 n g gam) (Cyc7.conj (hat7 n g gam)) =
        c7FinSum (fun x => Cyc7.mul (Cyc7.conj (g x)) (Cyc7.mul (hat7 n g gam) (Cyc7.conj (chi7 n gam x)))) (7 ^ n) := by
      intro gam _
      unfold hat7
      rw [c7FinSum_conj, ← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n)
      intro x _
      rw [Cyc7.conj_mul, ← Cyc7.mul_assoc, Cyc7.mul_comm _ (Cyc7.conj (g x)), Cyc7.mul_assoc]
    rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
    have h2 : ∀ x, x < 7 ^ n →
        c7FinSum (fun gam => Cyc7.mul (Cyc7.conj (g x)) (Cyc7.mul (hat7 n g gam) (Cyc7.conj (chi7 n gam x)))) (7 ^ n) =
        Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.mul (g x) (Cyc7.conj (g x))) := by
      intro x hx
      rw [c7FinSum_mul_left, f7_inversion n x g hx, Cyc7.mul_comm (Cyc7.conj (g x)), Cyc7.mul_assoc]
    rw [c7FinSum_congr (7 ^ n) h2, c7FinSum_mul_left]
  have htr := congrArg Cyc7.tr hpl
  have htr_sc : ∀ (c : Int) (z : Cyc7), Cyc7.tr (Cyc7.mul (Cyc7.ofInt c) z) = c * Cyc7.tr z := by
    intro c z
    cases z
    simp [Cyc7.ofInt, Cyc7.mul, Cyc7.tr]
    grind
  rw [c7FinSum_tr, htr_sc, c7FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (hat7 n g gam) (Cyc7.conj (hat7 n g gam)))) (7 ^ n) =
            2 * intFinSum (fun gam => Cyc7.galoisNorm (hat7 n g gam)) (7 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (7 ^ n)
    intro gam _
    exact Cyc7.tr_mul_conj_eq_2gnorm _
  have hr : intFinSum (fun x => Cyc7.tr (Cyc7.mul (g x) (Cyc7.conj (g x)))) (7 ^ n) =
            2 * intFinSum (fun x => Cyc7.galoisNorm (g x)) (7 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (7 ^ n)
    intro x _
    exact Cyc7.tr_mul_conj_eq_2gnorm _
  rw [hl, hr] at htr
  have hre : (7 ^ n : Int) * (2 * intFinSum (fun x => Cyc7.galoisNorm (g x)) (7 ^ n)) =
             2 * ((7 ^ n : Int) * intFinSum (fun x => Cyc7.galoisNorm (g x)) (7 ^ n)) := by grind
  rw [hre] at htr
  omega

theorem f7_corrC7_hat (n gam : Nat) (g : Nat → Cyc7) :
    hat7 n (corrC7 n g) gam = Cyc7.mul (hat7 n g (f7Neg n gam)) (Cyc7.conj (hat7 n g (f7Neg n gam))) := by
  unfold hat7 corrC7 derivC7
  have h1 : ∀ h, h < 7 ^ n →
      Cyc7.mul (c7FinSum (fun x => Cyc7.mul (g x) (Cyc7.conj (g (f7Add n x h)))) (7 ^ n)) (chi7 n gam h) =
      c7FinSum (fun x => Cyc7.mul (Cyc7.mul (g x) (chi7 n (f7Neg n gam) x))
                                  (Cyc7.mul (Cyc7.conj (g (f7Add n x h))) (Cyc7.conj (chi7 n (f7Neg n gam) (f7Add n x h))))) (7 ^ n) := by
    intro h _
    rw [← c7FinSum_mul_right]
    apply c7FinSum_congr (7 ^ n)
    intro x _
    have hchi : Cyc7.mul (chi7 n (f7Neg n gam) x) (Cyc7.conj (chi7 n (f7Neg n gam) (f7Add n x h))) = chi7 n gam h := by
      rw [chi7_add_right, Cyc7.conj_mul, ← Cyc7.mul_assoc, chi7_mul_conj, Cyc7.one_mul,
          chi7_comm n (f7Neg n gam) h, ← chi7_conj n h gam, Cyc7.conj_conj, chi7_comm]
    rw [← hchi]
    exact cyc7_mul4_swap (g x) (Cyc7.conj (g (f7Add n x h)))
      (chi7 n (f7Neg n gam) x) (Cyc7.conj (chi7 n (f7Neg n gam) (f7Add n x h)))
  rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
  have h2 : ∀ x, x < 7 ^ n →
      c7FinSum (fun h => Cyc7.mul (Cyc7.mul (g x) (chi7 n (f7Neg n gam) x))
                                  (Cyc7.mul (Cyc7.conj (g (f7Add n x h))) (Cyc7.conj (chi7 n (f7Neg n gam) (f7Add n x h))))) (7 ^ n) =
      Cyc7.mul (Cyc7.mul (g x) (chi7 n (f7Neg n gam) x))
               (Cyc7.conj (c7FinSum (fun y => Cyc7.mul (g y) (chi7 n (f7Neg n gam) y)) (7 ^ n))) := by
    intro x _
    rw [c7FinSum_mul_left, c7FinSum_conj]
    congr 1
    have hc : (fun h => Cyc7.mul (Cyc7.conj (g (f7Add n x h))) (Cyc7.conj (chi7 n (f7Neg n gam) (f7Add n x h)))) =
              (fun h => Cyc7.conj (Cyc7.mul (g (f7Add n h x)) (chi7 n (f7Neg n gam) (f7Add n h x)))) := by
      funext h
      rw [f7Add_comm, Cyc7.conj_mul]
    rw [hc, c7FinSum_f7Add_eq n (fun y => Cyc7.conj (Cyc7.mul (g y) (chi7 n (f7Neg n gam) y))) x]
  rw [c7FinSum_congr (7 ^ n) h2, c7FinSum_mul_right]

theorem f7_u2_c7_eq_l4 (n : Nat) (g : Nat → Cyc7) :
    intFinSum (fun gam => Cyc7.galoisNorm (Cyc7.mul (hat7 n g gam) (hat7 n g gam))) (7 ^ n) =
      (7 ^ n : Int) * U2_c7 n g := by
  have hp := f7_parseval_c7 n (corrC7 n g)
  unfold U2_c7 at hp ⊢
  rw [← hp]
  have hrew : intFinSum (fun gam => Cyc7.galoisNorm (hat7 n (corrC7 n g) gam)) (7 ^ n) =
              intFinSum (fun gam => Cyc7.galoisNorm (Cyc7.mul (hat7 n g (f7Neg n gam)) (hat7 n g (f7Neg n gam)))) (7 ^ n) := by
    apply intFinSum_congr (7 ^ n)
    intro gam _
    rw [f7_corrC7_hat n gam g, Cyc7.galoisNorm_mul_conj_eq_sq]
  rw [hrew]
  exact (intFinSum_f7Neg_eq n (fun u => Cyc7.galoisNorm (Cyc7.mul (hat7 n g u) (hat7 n g u)))).symm

def matSpecSum7 (n : Nat) (f : Nat → Int) (S : Nat → Nat → Nat) : Int :=
  intFinSum (fun h => Cyc7.galoisNorm (hat7Int n (f7Deriv n f h) (matVec7 n S h))) (7 ^ n)

theorem f7_symm_spec_eq_u2_quad (n : Nat) (f : Nat → Int) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 7 = S j i % 7) :
    matSpecSum7 n f S =
      U2_c7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (quadChi7 n (matScale4 S) x))) := by
  unfold matSpecSum7 U2_c7
  apply intFinSum_congr (7 ^ n)
  intro h _
  have hcorr : corrC7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (quadChi7 n (matScale4 S) x))) h =
               Cyc7.mul (quadChi7 n (matScale4 S) h) (hat7Int n (f7Deriv n f h) (matVec7 n S h)) := by
    unfold corrC7 derivC7 hat7Int hat7
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro x _
    rw [Cyc7.conj_mul, Cyc7.conj_conj]
    have hconj_int : Cyc7.conj (Cyc7.ofInt (f (f7Add n x h))) = Cyc7.ofInt (f (f7Add n x h)) := by
      simp [Cyc7.ofInt, Cyc7.conj]
    rw [hconj_int]
    rw [cyc7_mul4_swap, Cyc7.mul_comm (Cyc7.conj (quadChi7 n (matScale4 S) x)), quadChi7_deriv_of_symm n S hsym x h]
    have hmul_int : Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.ofInt (f (f7Add n x h))) = Cyc7.ofInt (f7Deriv n f h x) := by
      unfold f7Deriv
      simp [Cyc7.ofInt, Cyc7.mul]
    rw [hmul_int, Cyc7.mul_comm (Cyc7.ofInt _), Cyc7.mul_assoc, Cyc7.mul_comm (chi7 n (matVec7 n S h) x)]
  rw [hcorr]
  exact (Cyc7.galoisNorm_mul_zetaPow _ _).symm

theorem int_weighted_max_exists (w v : Nat → Int) (M : Int) (k : Nat)
    (hw : ∀ i, i < k → 0 <= w i) (hw_pos : 0 < intFinSum w k) (hM : M <= intFinSum (fun i => w i * v i) k) :
    ∃ i, i < k ∧ M <= intFinSum w k * v i := by
  by_cases hex : ∃ i, i < k ∧ M <= intFinSum w k * v i
  · exact hex
  · exfalso
    have hall : ∀ i, i < k → intFinSum w k * v i < M := by
      intro i hi
      by_cases hle : M <= intFinSum w k * v i
      · exact absurd ⟨i, hi, hle⟩ hex
      · omega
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
        have hle_pre : intFinSum (fun i => w i * (intFinSum w k * v i)) j <= intFinSum (fun i => w i * M) j :=
          intFinSum_mono j (fun i hi =>
            Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (hall i (Nat.lt_trans hi hj))) (hw i (Nat.lt_trans hi hj)))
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

/-- **MAIN THEOREM 1 (EXACT LINEAR-TO-QUADRATIC CORRELATION INVERSE ON `F_7^n`, CONSTANT = 3)**: -/
theorem f7_linear_symm_to_quadratic_correlation (n : Nat) (f : Nat → Int) (S : Nat → Nat → Nat)
    (hsym : ∀ i j, S i j % 7 = S j i % 7) (hL2 : 0 < L2_f7 n f) :
    let g : Nat → Cyc7 := fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (quadChi7 n (matScale4 S) x))
    ∃ gam, gam < 7 ^ n ∧ matSpecSum7 n f S <= 3 * Cyc7.galoisNorm (hat7 n g gam) * L2_f7 n f := by
  dsimp only
  let g : Nat → Cyc7 := fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (quadChi7 n (matScale4 S) x))
  have h7pos_all : ∀ k : Nat, (0 : Int) < (7 ^ k : Int) := by
    intro k
    induction k with
    | zero => decide
    | succ r ih =>
      rw [Int.pow_succ]
      omega
  have h7pos : (0 : Int) < (7 ^ n : Int) := h7pos_all n
  have hsum_g : intFinSum (fun x => Cyc7.galoisNorm (g x)) (7 ^ n) = 3 * L2_f7 n f := by
    unfold L2_f7
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (7 ^ n)
    intro x _
    unfold g quadChi7
    rw [Cyc7.mul_comm, chi7_conj]
    unfold chi7
    rw [Cyc7.galoisNorm_mul_zetaPow]
    simp [Cyc7.ofInt, Cyc7.galoisNorm, Cyc7.mul, Cyc7.conj]
  have hparse := f7_parseval_c7 n g
  rw [hsum_g] at hparse
  have hw_pos : 0 < intFinSum (fun gam => Cyc7.galoisNorm (hat7 n g gam)) (7 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h7pos (by omega)
  have hM : (7 ^ n : Int) * matSpecSum7 n f S <=
            intFinSum (fun gam => Cyc7.galoisNorm (hat7 n g gam) * Cyc7.galoisNorm (hat7 n g gam)) (7 ^ n) := by
    rw [f7_symm_spec_eq_u2_quad n f S hsym, ← f7_u2_c7_eq_l4 n g]
    exact intFinSum_mono (7 ^ n) (fun gam _ => Cyc7.galoisNorm_mul_self_le _)
  match int_weighted_max_exists
          (fun gam => Cyc7.galoisNorm (hat7 n g gam))
          (fun gam => Cyc7.galoisNorm (hat7 n g gam))
          ((7 ^ n : Int) * matSpecSum7 n f S) (7 ^ n)
          (fun gam _ => Cyc7.galoisNorm_nonneg _) hw_pos hM with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    refine ⟨gam, hgam, ?_⟩
    have hre : (7 ^ n : Int) * (3 * L2_f7 n f) * Cyc7.galoisNorm (hat7 n g gam) =
               (7 ^ n : Int) * (3 * Cyc7.galoisNorm (hat7 n g gam) * L2_f7 n f) := by grind
    rw [hre] at hineq
    by_cases hle : matSpecSum7 n f S <= 3 * Cyc7.galoisNorm (hat7 n g gam) * L2_f7 n f
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left
        (by omega : 3 * Cyc7.galoisNorm (hat7 n g gam) * L2_f7 n f < matSpecSum7 n f S) h7pos
      omega

/-- General all-dimension nonvacuity witness for `f7_linear_symm_to_quadratic_correlation`:
    for every `n : Nat`, the constant-1 function and symmetric matrix `S i j = (i + j) % 7`
    jointly satisfy `hsym` and `0 < L2_f7 n f`, yielding an explicit frequency `gam < 7 ^ n`. -/
theorem nonvacuity_f7_linear_symm_to_quadratic_correlation (n : Nat) :
    ∃ (f : Nat → Int) (S : Nat → Nat → Nat),
      (∀ i j, S i j % 7 = S j i % 7) ∧
      0 < L2_f7 n f ∧
      (∃ gam, gam < 7 ^ n ∧
        matSpecSum7 n f S <=
          3 * Cyc7.galoisNorm
            (hat7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (quadChi7 n (matScale4 S) x))) gam) *
            L2_f7 n f) := by
  let f : Nat → Int := fun _ => 1
  let S : Nat → Nat → Nat := fun i j => (i + j) % 7
  have hsym : ∀ i j, S i j % 7 = S j i % 7 := by
    intro i j
    simp only [S]
    rw [Nat.add_comm]
  have hsum1 : ∀ k, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      simp only [intFinSum, ih]
      omega
  have hL2 : 0 < L2_f7 n f := by
    unfold L2_f7
    have heq : intFinSum (fun x => f x * f x) (7 ^ n) = ((7 ^ n : Nat) : Int) := by
      have hc : intFinSum (fun x => f x * f x) (7 ^ n) = intFinSum (fun _ => (1 : Int)) (7 ^ n) :=
        intFinSum_congr (7 ^ n) (fun _ _ => rfl)
      rw [hc, hsum1]
    rw [heq]
    exact Int.natCast_pos.mpr (Nat.pow_pos (a := 7) (by omega))
  exact ⟨f, S, hsym, hL2, f7_linear_symm_to_quadratic_correlation n f S hsym hL2⟩

/-! ### Part 4: M04 CUBIC FRONTIER — Symmetric 3-Tensor Calculus, Char-7 Cubic Surjectivity (`6*T`) & `U^4` Invariance! -/

/-- Exact trilinear form `T(x, y, z) = ∑_{i,j,k < n} T_{ijk} x_i y_j z_k mod 7` on `F_7^n`. -/
def trilin7 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z : Nat) : Nat :=
  natFinSum (fun i => natFinSum (fun j => natFinSum (fun k =>
    T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n) n % 7

def tensorScale6 (T : Nat → Nat → Nat → Nat) (i j k : Nat) : Nat := (6 * T i j k) % 7

def cubicChi7 (n : Nat) (T : Nat → Nat → Nat → Nat) (x : Nat) : Cyc7 :=
  Cyc7.zetaPow (trilin7 n T x x x)

theorem trilin7_add_1 (n : Nat) (T : Nat → Nat → Nat → Nat) (x1 x2 y z : Nat) :
    trilin7 n T (f7Add n x1 x2) y z = (trilin7 n T x1 y z + trilin7 n T x2 y z) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro i hi
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro j _
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro k _
  rw [getDigit7_f7Add n x1 x2 i hi]
  rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), Nat.mod_mod,
      ← Nat.mul_mod (T i j k), ← Nat.mul_mod (T i j k * _), ← Nat.mul_mod]
  congr 1
  grind

theorem trilin7_add_2 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y1 y2 z : Nat) :
    trilin7 n T x (f7Add n y1 y2) z = (trilin7 n T x y1 z + trilin7 n T x y2 z) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro i _
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro j hj
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro k _
  rw [getDigit7_f7Add n y1 y2 j hj]
  rw [Nat.mul_mod, Nat.mul_mod (T i j k * getDigit7 x i), Nat.mod_mod,
      ← Nat.mul_mod (T i j k * getDigit7 x i), ← Nat.mul_mod]
  congr 1
  grind

theorem trilin7_add_3 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z1 z2 : Nat) :
    trilin7 n T x y (f7Add n z1 z2) = (trilin7 n T x y z1 + trilin7 n T x y z2) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro i _
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro j _
  rw [← natFinSum_add]
  apply natFinSum_mod7_congr n
  intro k hk
  rw [getDigit7_f7Add n z1 z2 k hk]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  congr 1
  grind

/-- Exact 3rd discrete derivative of ANY cubic phase `cubicChi7 n T` is a constant in `x`:
    `derivC7 (derivC7 (derivC7 (cubicChi7 n T) h1) h2) h3 x = conj (zetaPow (sym6Trilin7 n T h1 h2 h3))`! -/
def sym6Trilin7 (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 h3 : Nat) : Nat :=
  (trilin7 n T h1 h2 h3 + trilin7 n T h1 h3 h2 + trilin7 n T h2 h1 h3 +
   trilin7 n T h2 h3 h1 + trilin7 n T h3 h1 h2 + trilin7 n T h3 h2 h1) % 7

theorem cubicChi7_deriv3_const (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 h3 x : Nat) :
    derivC7 n (derivC7 n (derivC7 n (cubicChi7 n T) h1) h2) h3 x =
      Cyc7.conj (Cyc7.zetaPow (sym6Trilin7 n T h1 h2 h3)) := by
  have hstep : ∀ (P : Nat → Nat) (h y : Nat),
      derivC7 n (fun u => Cyc7.zetaPow (P u)) h y = Cyc7.zetaPow ((P y + 6 * P (f7Add n y h)) % 7) := by
    intro P h y
    unfold derivC7
    rw [Cyc7.zetaPow_conj, ← Cyc7.zetaPow_add, Cyc7.zetaPow_mod]
  let P0 : Nat → Nat := fun u => trilin7 n T u u u
  let P1 : Nat → Nat := fun u => (P0 u + 6 * P0 (f7Add n u h1)) % 7
  let P2 : Nat → Nat := fun u => (P1 u + 6 * P1 (f7Add n u h2)) % 7
  have hd1 : derivC7 n (cubicChi7 n T) h1 = fun u => Cyc7.zetaPow (P1 u) :=
    funext (fun u => hstep P0 h1 u)
  have hd2 : derivC7 n (derivC7 n (cubicChi7 n T) h1) h2 = fun u => Cyc7.zetaPow (P2 u) := by
    rw [hd1]
    exact funext (fun u => hstep P1 h2 u)
  rw [hd2, hstep P2 h3 x, Cyc7.zetaPow_conj, ← Cyc7.zetaPow_mod (6 * sym6Trilin7 n T h1 h2 h3)]
  congr 1
  have hexp1 : ∀ u v, P0 (f7Add n u v) =
      (trilin7 n T u u u + trilin7 n T u u v + trilin7 n T u v u + trilin7 n T u v v +
       trilin7 n T v u u + trilin7 n T v u v + trilin7 n T v v u + trilin7 n T v v v) % 7 := by
    intro u v
    unfold P0
    rw [trilin7_add_1, trilin7_add_2, trilin7_add_2, trilin7_add_3, trilin7_add_3, trilin7_add_3, trilin7_add_3]
    omega
  have hP1_exp : ∀ u, P1 u = (6 * (trilin7 n T u u h1 + trilin7 n T u h1 u + trilin7 n T h1 u u +
                                    trilin7 n T u h1 h1 + trilin7 n T h1 u h1 + trilin7 n T h1 h1 u +
                                    trilin7 n T h1 h1 h1)) % 7 := by
    intro u
    unfold P1
    rw [hexp1 u h1]
    unfold P0
    omega
  have hP2_exp : ∀ u, P2 u =
      (trilin7 n T u h2 h1 + trilin7 n T h2 u h1 + trilin7 n T u h1 h2 + trilin7 n T h2 h1 u +
       trilin7 n T h1 u h2 + trilin7 n T h1 h2 u +
       trilin7 n T h2 h2 h1 + trilin7 n T h2 h1 h2 + trilin7 n T h1 h2 h2 +
       trilin7 n T h2 h1 h1 + trilin7 n T h1 h2 h1 + trilin7 n T h1 h1 h2) % 7 := by
    intro u
    unfold P2
    rw [hP1_exp u, hP1_exp (f7Add n u h2)]
    rw [trilin7_add_1 n T u h2 (f7Add n u h2) h1, trilin7_add_2 n T u u h2 h1, trilin7_add_2 n T h2 u h2 h1,
        trilin7_add_1 n T u h2 h1 (f7Add n u h2), trilin7_add_3 n T u h1 u h2, trilin7_add_3 n T h2 h1 u h2,
        trilin7_add_2 n T h1 u h2 (f7Add n u h2), trilin7_add_3 n T h1 u u h2, trilin7_add_3 n T h1 h2 u h2,
        trilin7_add_1 n T u h2 h1 h1, trilin7_add_2 n T h1 u h2 h1, trilin7_add_3 n T h1 h1 u h2]
    omega
  rw [hP2_exp x, hP2_exp (f7Add n x h3)]
  rw [trilin7_add_1 n T x h3 h2 h1, trilin7_add_2 n T h2 x h3 h1,
      trilin7_add_1 n T x h3 h1 h2, trilin7_add_3 n T h2 h1 x h3,
      trilin7_add_2 n T h1 x h3 h2, trilin7_add_3 n T h1 h2 x h3]
  unfold sym6Trilin7
  omega

/-- **MAIN THEOREM 2 (CHARACTERISTIC-7 CUBIC SYMMETRY SURJECTIVITY — ZERO NON-CLASSICAL OBSTRUCTION!)**:
    For EVERY symmetric 3-tensor `T` over `F_7` (arbitrary diagonal!), scaling by `6` (`6 * 6 ≡ 1 mod 7`)
    recovers the EXACT trilinear phase `conj (zetaPow (trilin7 n T h1 h2 h3))` as its 3rd discrete derivative! -/
theorem cubicChi7_deriv3_of_symm (n : Nat) (T : Nat → Nat → Nat → Nat)
    (hs12 : ∀ i j k, T i j k % 7 = T j i k % 7)
    (hs23 : ∀ i j k, T i j k % 7 = T i k j % 7) (h1 h2 h3 x : Nat) :
    derivC7 n (derivC7 n (derivC7 n (cubicChi7 n (tensorScale6 T)) h1) h2) h3 x =
      Cyc7.conj (Cyc7.zetaPow (trilin7 n T h1 h2 h3)) := by
  rw [cubicChi7_deriv3_const]
  congr 1
  rw [← Cyc7.zetaPow_mod (sym6Trilin7 n (tensorScale6 T) h1 h2 h3), ← Cyc7.zetaPow_mod (trilin7 n T h1 h2 h3)]
  congr 1
  have hsw12 : ∀ a b c, trilin7 n T a b c = trilin7 n T b a c := by
    intro a b c
    unfold trilin7
    rw [natFinSum_swap]
    apply natFinSum_mod7_congr n
    intro j _
    apply natFinSum_mod7_congr n
    intro i _
    apply natFinSum_mod7_congr n
    intro k _
    have hs := hs12 i j k
    rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), hs,
        ← Nat.mul_mod (T j i k), ← Nat.mul_mod (T j i k * _), ← Nat.mul_mod]
    congr 1
    grind
  have hsw23 : ∀ a b c, trilin7 n T a b c = trilin7 n T a c b := by
    intro a b c
    unfold trilin7
    apply natFinSum_mod7_congr n
    intro i _
    rw [natFinSum_swap]
    apply natFinSum_mod7_congr n
    intro k _
    apply natFinSum_mod7_congr n
    intro j _
    have hs := hs23 i j k
    rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), hs,
        ← Nat.mul_mod (T i k j), ← Nat.mul_mod (T i k j * _), ← Nat.mul_mod]
    congr 1
    grind
  have hsc6 : ∀ a b c, trilin7 n (tensorScale6 T) a b c = (6 * trilin7 n T a b c) % 7 := by
    intro a b c
    unfold trilin7 tensorScale6
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natFinSum_mul_left]
    apply natFinSum_mod7_congr n
    intro i _
    rw [← natFinSum_mul_left]
    apply natFinSum_mod7_congr n
    intro j _
    rw [← natFinSum_mul_left]
    apply natFinSum_mod7_congr n
    intro k _
    rw [Nat.mul_mod, Nat.mul_mod ((6 * T i j k) % 7 * _), Nat.mul_mod ((6 * T i j k) % 7), Nat.mod_mod,
        ← Nat.mul_mod (6 * T i j k), ← Nat.mul_mod (6 * T i j k * _), ← Nat.mul_mod]
    congr 1
    grind
  have hp1 : trilin7 n T h1 h3 h2 = trilin7 n T h1 h2 h3 := hsw23 h1 h3 h2
  have hp2 : trilin7 n T h2 h1 h3 = trilin7 n T h1 h2 h3 := hsw12 h2 h1 h3
  have hp3 : trilin7 n T h2 h3 h1 = trilin7 n T h1 h2 h3 := by
    rw [hsw23 h2 h3 h1, hsw12 h2 h1 h3]
  have hp4 : trilin7 n T h3 h1 h2 = trilin7 n T h1 h2 h3 := by
    rw [hsw12 h3 h1 h2, hsw23 h1 h3 h2]
  have hp5 : trilin7 n T h3 h2 h1 = trilin7 n T h1 h2 h3 := by
    rw [hsw12 h3 h2 h1, hsw23 h2 h3 h1, hsw12 h2 h1 h3]
  unfold sym6Trilin7
  rw [hsc6 h1 h2 h3, hsc6 h1 h3 h2, hsc6 h2 h1 h3, hsc6 h2 h3 h1, hsc6 h3 h1 h2, hsc6 h3 h2 h1,
      hp1, hp2, hp3, hp4, hp5]
  have hlt : trilin7 n T h1 h2 h3 < 7 := Nat.mod_lt _ (by omega)
  omega

/-- General nonvacuity & nontrivial diagonal realization witness for `cubicChi7_deriv3_of_symm`:
    the diagonal unit 3-tensor `T i j k = if i = j ∧ j = k then 1 else 0` is fully symmetric
    for every dimension `n`, satisfies `cubicChi7_deriv3_of_symm`, and evaluates nontrivially
    (`trilin7 (n + 1) T 1 1 1 = 1`) on the basis vector `e_0 = 1`. -/
theorem nonvacuity_cubicChi7_deriv3_of_symm (n : Nat) :
    let T : Nat → Nat → Nat → Nat := fun i j k => if i = j ∧ j = k then 1 else 0
    (∀ i j k, T i j k % 7 = T j i k % 7) ∧
    (∀ i j k, T i j k % 7 = T i k j % 7) ∧
    (∀ h1 h2 h3 x,
      derivC7 (n + 1) (derivC7 (n + 1) (derivC7 (n + 1) (cubicChi7 (n + 1) (tensorScale6 T)) h1) h2) h3 x =
        Cyc7.conj (Cyc7.zetaPow (trilin7 (n + 1) T h1 h2 h3))) ∧
    trilin7 (n + 1) T 1 1 1 = 1 := by
  let T : Nat → Nat → Nat → Nat := fun i j k => if i = j ∧ j = k then 1 else 0
  have hs12 : ∀ i j k, T i j k % 7 = T j i k % 7 := by
    intro i j k
    have hiff : (i = j ∧ j = k) ↔ (j = i ∧ i = k) := by omega
    simp only [T, hiff]
  have hs23 : ∀ i j k, T i j k % 7 = T i k j % 7 := by
    intro i j k
    have hiff : (i = j ∧ j = k) ↔ (i = k ∧ k = j) := by omega
    simp only [T, hiff]
  have hval : trilin7 (n + 1) T 1 1 1 = 1 := by
    unfold trilin7
    have hd0 : getDigit7 1 0 = 1 := rfl
    have hdp : ∀ m, 0 < m → getDigit7 1 m = 0 := by
      intro m hm
      unfold getDigit7
      have h7m : 1 < 7 ^ m := by
        cases m with
        | zero => omega
        | succ r =>
          have hp : 1 <= 7 ^ r := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]
          omega
      rw [Nat.div_eq_of_lt h7m]
    have hsum_tail : ∀ f : Nat → Nat, (∀ m, 0 < m → f m = 0) → ∀ r, natFinSum f (r + 1) = f 0 := by
      intro f hf r
      induction r with
      | zero => simp [natFinSum]
      | succ s ih =>
        change natFinSum f (s + 1) + f (s + 1) = f 0
        rw [ih, hf (s + 1) (by omega), Nat.add_zero]
    have h1 : ∀ i, natFinSum (fun j => natFinSum (fun k =>
        T i j k * getDigit7 1 i * getDigit7 1 j * getDigit7 1 k) (n + 1)) (n + 1) =
        T i 0 0 * getDigit7 1 i * getDigit7 1 0 * getDigit7 1 0 := by
      intro i
      have hinner : ∀ j, natFinSum (fun k =>
          T i j k * getDigit7 1 i * getDigit7 1 j * getDigit7 1 k) (n + 1) =
          T i j 0 * getDigit7 1 i * getDigit7 1 j * getDigit7 1 0 := by
        intro j
        exact hsum_tail _ (fun k hk => by rw [hdp k hk]; simp) n
      rw [natFinSum_congr (n + 1) (fun j _ => hinner j)]
      exact hsum_tail _ (fun j hj => by rw [hdp j hj]; simp) n
    rw [natFinSum_congr (n + 1) (fun i _ => h1 i)]
    rw [hsum_tail _ (fun i hi => by rw [hdp i hi]; simp) n]
    simp [T, hd0]
  exact ⟨hs12, hs23, fun h1 h2 h3 x => cubicChi7_deriv3_of_symm (n + 1) T hs12 hs23 h1 h2 h3 x, hval⟩

/-- **MAIN THEOREM 3 (EXACT `U^4` CUBIC PHASE INVARIANCE ON `F_7^n` OVER `Z[ζ_7]`)**:
    For EVERY `g : Nat → Cyc7` and EVERY 3-tensor `T` over `F_7`:
      `U4_c7 n (fun x => mul (g x) (cubicChi7 n T x)) = U4_c7 n g`! -/
theorem f7_U4_mul_cubicChi_eq (n : Nat) (g : Nat → Cyc7) (T : Nat → Nat → Nat → Nat) :
    U4_c7 n (fun x => Cyc7.mul (g x) (cubicChi7 n T x)) = U4_c7 n g := by
  unfold U4_c7 U3_c7 U2_c7
  apply intFinSum_congr (7 ^ n)
  intro h1 _
  apply intFinSum_congr (7 ^ n)
  intro h2 _
  apply intFinSum_congr (7 ^ n)
  intro h3 _
  have hcorr : corrC7 n (derivC7 n (derivC7 n (fun x => Cyc7.mul (g x) (cubicChi7 n T x)) h1) h2) h3 =
               Cyc7.mul (Cyc7.zetaPow (6 * sym6Trilin7 n T h1 h2 h3))
                        (corrC7 n (derivC7 n (derivC7 n g h1) h2) h3) := by
    unfold corrC7
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro x _
    have h1_e : derivC7 n (fun y => Cyc7.mul (g y) (cubicChi7 n T y)) h1 =
                fun y => Cyc7.mul (derivC7 n g h1 y) (derivC7 n (cubicChi7 n T) h1 y) :=
      funext (fun y => derivC7_mul n g (cubicChi7 n T) h1 y)
    have h2_e : derivC7 n (derivC7 n (fun y => Cyc7.mul (g y) (cubicChi7 n T y)) h1) h2 =
                fun y => Cyc7.mul (derivC7 n (derivC7 n g h1) h2 y) (derivC7 n (derivC7 n (cubicChi7 n T) h1) h2 y) := by
      rw [h1_e]
      exact funext (fun y => derivC7_mul n _ _ h2 y)
    rw [h2_e, derivC7_mul, cubicChi7_deriv3_const, Cyc7.zetaPow_conj, Cyc7.mul_comm]
  rw [hcorr]
  exact Cyc7.galoisNorm_mul_zetaPow _ _

end Erdos142.F7LinearCubicSymmetry
