set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M036 — Exact 7th Cyclotomic Ring `Z[ζ_7]`, `F_7^n` Fourier Analysis, `U^2` Inverse & Large-Spectrum Bound

- **Original atlas filename:** `F7_Cyclotomic_Zeta7_Core.lean`
- **Namespace:** `Erdos142.F7CyclotomicZeta7`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract had no mathematical defects
in any of its 63 theorem statements, but failed Lean 4.36.0 Core compilation due solely
to proof-engineering and API issues (`conj_conj` closing early under `simp`, rewrite
ordering in `galoisNorm_mul_conj_eq_sq`, `f7_orthogonality`, `f7_parseval_galoisNorm`,
and `f7_corr_hat`, single-line `;` tactics parsed inside `by omega` / `by_cases` / `split`
in `zetaPow_conj`, `c7FinSum_indicator`, `c7FinSum_base7_split`, `c7FinSum_f7Add_eq`,
`chi7_sum_single`, `f7_inversion`, and `int_weighted_max_exists`, the `c7FinSum_swap`
zero-case rewrite mismatch, nonlinear mod-7 product arithmetic in `f7Dot_add_right` and
`f7Dot_neg_right`, over-eager `Cyc7.ofInt` unfolding before induction-hypothesis rewrites,
and Lean 4.36.0's `Int.ofNat_pos` rename to `Int.natCast_pos`). All 63 original theorems
are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core,
accompanied by three normalization/positive-definiteness checks for `Cyc7.galoisNorm`
(`galoisNorm_eq_zero_iff`, `galoisNorm_ofInt`, `galoisNorm_zetaPow`) and a general
nonvacuity witness (`nonvacuity_f7_u2_inverse`) showing that the hypothesis `0 < L2_f7 n f`
of `f7_u2_inverse_exact` is satisfied for every dimension `n : Nat`.

**Exact formal boundary:** This module unconditionally machine-checks, for all `n : Nat`
and arbitrary functions `f : Nat → Int` (or `g : Nat → Cyc7`), (1) exact ring,
conjugation, trace, and Galois-2 (`σ_2 : ζ_7 ↦ ζ_7^2`) identities in `Z[ζ_7]`, including
the 21-square non-negativity and positive-definiteness of the Galois-averaged squared
modulus `galoisNorm u = |u(ζ_7)|^2 + |u(ζ_7^2)|^2 + |u(ζ_7^3)|^2 = 3*p.a0 - p.a2 - p.a3`,
the exact 3-cycle identity `galoisNorm u ^ 2 - galoisNorm (u ^ 2) = 2 * galoisNorm (u * σ_2(u))`,
and the root-of-unity trace lower bound `-2 * galoisNorm u <= tr (u * conj u * ζ_7^r)`;
(2) base-7 vector-space group operations, translation invariance, character orthogonality,
Fourier inversion, Galois-norm Parseval (`factor = 3`), and the autocorrelation transform
on `F_7^n`; and (3) the exact `U^2 = ℓ^4` Galois-norm identity, the exact `U^2` inverse
theorem `U2_f7 n f <= galoisNorm (hat7Int n f γ) * L2_f7 n f` whenever `0 < L2_f7 n f`,
and the large-spectrum bound `specCard7 n f eta * eta <= 3 * 7^n * L2_f7 n f`. These are
classical finite harmonic-analysis results formulated algebraically over `Z[ζ_7]`;
higher-order Gowers `U^k` (`k >= 3`) inverse theory, 5-AP counting bounds, and asymptotic
bounds for `r_k(N)` are outside this module's scope.
-/

namespace Erdos142.F7CyclotomicZeta7

/-! ### Part 1: Exact 7th Cyclotomic Ring `Z[ζ_7]` & Galois-2 3-Cycle Identity -/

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

/-- Complex conjugation `ζ_7 ↦ ζ_7^6 = -1 - ζ_7 - ... - ζ_7^5`. -/
def conj (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a1, -u.a1, u.a5 - u.a1, u.a4 - u.a1, u.a3 - u.a1, u.a2 - u.a1⟩

/-- Galois automorphism `σ_2 : ζ_7 ↦ ζ_7^2` (generates a single 3-cycle on the 3 real places). -/
def galois2 (u : Cyc7) : Cyc7 :=
  ⟨u.a0 - u.a3, u.a4 - u.a3, u.a1 - u.a3, u.a5 - u.a3, u.a2 - u.a3, -u.a3⟩

/-- Exact field trace `Tr_{Q(ζ_7)/Q}(u) = 6*a0 - a1 - a2 - a3 - a4 - a5`. -/
def tr (u : Cyc7) : Int := 6 * u.a0 - u.a1 - u.a2 - u.a3 - u.a4 - u.a5

/-- Exact Galois-averaged squared modulus `|u(ζ)|^2 + |u(ζ^2)|^2 + |u(ζ^3)|^2 = 3*p.a0 - p.a2 - p.a3`. -/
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

private theorem two_mul_galoisNorm_sq_decomp (a0 a1 a2 a3 a4 a5 : Int) :
    2 * galoisNorm ⟨a0, a1, a2, a3, a4, a5⟩ =
      (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
      (a0 - a4) * (a0 - a4) + (a0 - a5) * (a0 - a5) + (a1 - a2) * (a1 - a2) +
      (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) + (a1 - a5) * (a1 - a5) +
      (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a2 - a5) * (a2 - a5) +
      (a3 - a4) * (a3 - a4) + (a3 - a5) * (a3 - a5) + (a4 - a5) * (a4 - a5) +
      a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 := by
  unfold galoisNorm mul conj
  dsimp only
  grind

/-- 21-square exact non-negativity of `galoisNorm` on `Z[ζ_7]`. -/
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
    have hid := two_mul_galoisNorm_sq_decomp a0 a1 a2 a3 a4 a5
    omega

/-- Positive-definiteness of `galoisNorm` on `Z[ζ_7]`. -/
theorem galoisNorm_eq_zero_iff (u : Cyc7) : galoisNorm u = 0 ↔ u = zero := by
  constructor
  · intro h0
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
      have hid := two_mul_galoisNorm_sq_decomp a0 a1 a2 a3 a4 a5
      have ha0 : a0 * a0 = 0 := by omega
      have ha1 : a1 * a1 = 0 := by omega
      have ha2 : a2 * a2 = 0 := by omega
      have ha3 : a3 * a3 = 0 := by omega
      have ha4 : a4 * a4 = 0 := by omega
      have ha5 : a5 * a5 = 0 := by omega
      have hsq0 : ∀ x : Int, x * x = 0 → x = 0 := fun x hx =>
        (Int.mul_eq_zero.mp hx).elim id id
      rw [hsq0 a0 ha0, hsq0 a1 ha1, hsq0 a2 ha2, hsq0 a3 ha3, hsq0 a4 ha4, hsq0 a5 ha5]
      rfl
  · intro hz
    subst hz
    rfl

/-- Exact normalization of `galoisNorm` on rational integers `ofInt c`. -/
theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 3 * c * c := by
  unfold galoisNorm ofInt mul conj
  dsimp only
  grind

theorem galoisNorm_mul_conj_eq_sq (u : Cyc7) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj]
    rw [mul_assoc u (conj u), ← mul_assoc (conj u) (conj u) u, mul_comm (mul (conj u) (conj u)) u, ← mul_assoc]
  rw [h1]

/-- Exact `Z[ζ_7]` Galois-2 3-cycle identity:
    `galoisNorm u ^ 2 - galoisNorm (u ^ 2) = 2 * galoisNorm (u * σ_2(u)) >= 0`. -/
theorem galoisNorm_sq_sub_mul_self (u : Cyc7) :
    galoisNorm u * galoisNorm u - galoisNorm (mul u u) = 2 * galoisNorm (mul u (galois2 u)) := by
  cases u
  unfold galoisNorm mul conj galois2
  dsimp only
  grind

theorem galoisNorm_mul_self_le (u : Cyc7) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 := galoisNorm_sq_sub_mul_self u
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

/-- Exact normalization of `galoisNorm` on 7th roots of unity `ζ_7^r`. -/
theorem galoisNorm_zetaPow (r : Nat) : galoisNorm (zetaPow r) = 3 := by
  have hfin : ∀ k : Fin 7, galoisNorm (zetaPow k.val) = 3 := by decide
  have h := hfin ⟨r % 7, Nat.mod_lt r (by omega)⟩
  dsimp only at h
  rw [zetaPow_mod] at h
  exact h

/-- Exact root-of-unity trace lower bound over `Z[ζ_7]`:
    `-2 * galoisNorm u <= tr (mul (mul u (conj u)) (zetaPow r))`. -/
theorem tr_mul_conj_zeta_lb (u : Cyc7) (r : Nat) :
    -2 * galoisNorm u <= tr (mul (mul u (conj u)) (zetaPow r)) := by
  have hnn : 0 <= 2 * galoisNorm (mul u (add one (zetaPow r))) := by
    have hgn := galoisNorm_nonneg (mul u (add one (zetaPow r)))
    omega
  have hr : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
  have hid : 2 * galoisNorm (mul u (add one (zetaPow r))) =
             4 * galoisNorm u + 2 * tr (mul (mul u (conj u)) (zetaPow r)) := by
    cases u
    unfold zetaPow
    match hr with
    | Or.inl h0 =>
      rw [h0]
      unfold galoisNorm tr add mul conj one
      dsimp only
      grind
    | Or.inr (Or.inl h1) =>
      rw [h1]
      unfold galoisNorm tr add mul conj one z1
      dsimp only
      grind
    | Or.inr (Or.inr (Or.inl h2)) =>
      rw [h2]
      unfold galoisNorm tr add mul conj one z2
      dsimp only
      grind
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      rw [h3]
      unfold galoisNorm tr add mul conj one z3
      dsimp only
      grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) =>
      rw [h4]
      unfold galoisNorm tr add mul conj one z4
      dsimp only
      grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) =>
      rw [h5]
      unfold galoisNorm tr add mul conj one z5
      dsimp only
      grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) =>
      rw [h6]
      unfold galoisNorm tr add mul conj one z6
      dsimp only
      grind
  omega

end Cyc7

/-! ### Part 2: Finite Sums, Base-7 Vector Space `F_7^n` & Exact Harmonic Analysis -/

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

theorem chi7_conj (n a x : Nat) : Cyc7.conj (chi7 n a x) = chi7 n a (f7Neg n x) := by
  unfold chi7
  rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]

theorem chi7_sub_left (n a b x : Nat) :
    chi7 n (f7Sub n a b) x = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n b x)) := by
  rw [chi7_comm, chi7_comm n a x, chi7_comm n b x, f7Sub, chi7_add_right, chi7_conj]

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
        simp only [ite_eq_left hcm, ite_eq_left hcd, ite_eq_left hc0, Cyc7.ofInt, Cyc7.mul]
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

def L2_f7 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) (7 ^ n)

def f7Corr (n : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun x => f x * f (f7Add n x h)) (7 ^ n)

def U2_f7 (n : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => f7Corr n f h * f7Corr n f h) (7 ^ n)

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

/-- Exact `F_7^n` Parseval identity over `Z[ζ_7]` (exact Galois-norm factor = 3). -/
theorem f7_parseval_galoisNorm (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam)) (7 ^ n) = 3 * (7 ^ n : Int) * L2_f7 n f := by
  have hpl : c7FinSum (fun gam => Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam))) (7 ^ n) =
             Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.ofInt (L2_f7 n f)) := by
    unfold hat7Int
    have h1 : ∀ gam, gam < 7 ^ n →
        Cyc7.mul (hat7 n (fun x => Cyc7.ofInt (f x)) gam) (Cyc7.conj (hat7 n (fun x => Cyc7.ofInt (f x)) gam)) =
        c7FinSum (fun x => Cyc7.mul (Cyc7.conj (Cyc7.ofInt (f x))) (Cyc7.mul (hat7 n (fun y => Cyc7.ofInt (f y)) gam) (Cyc7.conj (chi7 n gam x)))) (7 ^ n) := by
      intro gam _
      unfold hat7
      rw [c7FinSum_conj, ← c7FinSum_mul_left]
      apply c7FinSum_congr (7 ^ n)
      intro x _
      rw [Cyc7.conj_mul, ← Cyc7.mul_assoc,
          Cyc7.mul_comm (c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x)) (7 ^ n)),
          Cyc7.mul_assoc]
    rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
    have h2 : ∀ x, x < 7 ^ n →
        c7FinSum (fun gam => Cyc7.mul (Cyc7.conj (Cyc7.ofInt (f x))) (Cyc7.mul (hat7 n (fun y => Cyc7.ofInt (f y)) gam) (Cyc7.conj (chi7 n gam x)))) (7 ^ n) =
        Cyc7.mul (Cyc7.ofInt (7 ^ n : Int)) (Cyc7.ofInt (f x * f x)) := by
      intro x hx
      rw [c7FinSum_mul_left, f7_inversion n x _ hx,
          Cyc7.mul_comm (Cyc7.conj (Cyc7.ofInt (f x))), Cyc7.mul_assoc]
      congr 1
      simp [Cyc7.ofInt, Cyc7.conj, Cyc7.mul]
    rw [c7FinSum_congr (7 ^ n) h2, c7FinSum_mul_left]
    congr 1
    unfold L2_f7
    have haux : ∀ k, c7FinSum (fun x => Cyc7.ofInt (f x * f x)) k =
                     Cyc7.ofInt (intFinSum (fun x => f x * f x) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c7FinSum, intFinSum]
        rw [ihr]
        simp [Cyc7.ofInt, Cyc7.add]
    exact haux (7 ^ n)
  have htr := congrArg Cyc7.tr hpl
  rw [c7FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)))) (7 ^ n) =
            2 * intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam)) (7 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (7 ^ n)
    intro gam _
    exact Cyc7.tr_mul_conj_eq_2gnorm _
  rw [hl] at htr
  simp [Cyc7.ofInt, Cyc7.mul, Cyc7.tr] at htr
  have hrhs : 6 * ((7 ^ n : Int) * L2_f7 n f) = 2 * (3 * (7 ^ n : Int) * L2_f7 n f) := by grind
  omega

theorem f7_corr_hat (n gam : Nat) (f : Nat → Int) :
    hat7Int n (f7Corr n f) gam = Cyc7.mul (hat7Int n f gam) (Cyc7.conj (hat7Int n f gam)) := by
  have hcorr_c7 : ∀ h, Cyc7.ofInt (f7Corr n f h) =
      c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.ofInt (f (f7Add n x h)))) (7 ^ n) := by
    intro h
    unfold f7Corr
    have haux : ∀ k, Cyc7.ofInt (intFinSum (fun x => f x * f (f7Add n x h)) k) =
        c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.ofInt (f (f7Add n x h)))) k := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [intFinSum, c7FinSum]
        rw [← ihr]
        simp [Cyc7.ofInt, Cyc7.mul, Cyc7.add]
    exact haux (7 ^ n)
  unfold hat7Int hat7
  have h1 : ∀ h, h < 7 ^ n →
      Cyc7.mul (Cyc7.ofInt (f7Corr n f h)) (chi7 n gam h) =
      c7FinSum (fun x => Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (chi7 n gam x)))
                                  (Cyc7.mul (Cyc7.ofInt (f (f7Add n x h))) (chi7 n gam (f7Add n x h)))) (7 ^ n) := by
    intro h hh
    rw [hcorr_c7 h, ← c7FinSum_mul_right]
    apply c7FinSum_congr (7 ^ n)
    intro x _
    have hchi : Cyc7.mul (Cyc7.conj (chi7 n gam x)) (chi7 n gam (f7Add n x h)) = chi7 n gam h := by
      rw [chi7_conj, ← chi7_add_right, ← f7Add_assoc, f7Add_comm n (f7Neg n x) x,
          f7Add_neg_self, f7Add_comm, f7Add_zero_right n h hh]
    rw [← hchi]
    rw [Cyc7.mul_assoc (Cyc7.ofInt (f x)),
        ← Cyc7.mul_assoc (Cyc7.ofInt (f (f7Add n x h))),
        Cyc7.mul_comm (Cyc7.ofInt (f (f7Add n x h))) (Cyc7.conj (chi7 n gam x)),
        Cyc7.mul_assoc (Cyc7.conj (chi7 n gam x)),
        ← Cyc7.mul_assoc (Cyc7.ofInt (f x))]
  rw [c7FinSum_congr (7 ^ n) h1, c7FinSum_swap]
  have h2 : ∀ x, x < 7 ^ n →
      c7FinSum (fun h => Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (chi7 n gam x)))
                                  (Cyc7.mul (Cyc7.ofInt (f (f7Add n x h))) (chi7 n gam (f7Add n x h)))) (7 ^ n) =
      Cyc7.mul (Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (chi7 n gam x)))
               (c7FinSum (fun y => Cyc7.mul (Cyc7.ofInt (f y)) (chi7 n gam y)) (7 ^ n)) := by
    intro x _
    rw [c7FinSum_mul_left]
    have hc : (fun h => Cyc7.mul (Cyc7.ofInt (f (f7Add n x h))) (chi7 n gam (f7Add n x h))) =
              (fun h => Cyc7.mul (Cyc7.ofInt (f (f7Add n h x))) (chi7 n gam (f7Add n h x))) := by
      funext h
      rw [f7Add_comm]
    rw [hc, c7FinSum_f7Add_eq n (fun y => Cyc7.mul (Cyc7.ofInt (f y)) (chi7 n gam y)) x]
  rw [c7FinSum_congr (7 ^ n) h2, c7FinSum_mul_right, Cyc7.mul_comm, c7FinSum_conj]
  congr 1
  apply c7FinSum_congr (7 ^ n)
  intro x _
  rw [Cyc7.conj_mul]
  simp [Cyc7.ofInt, Cyc7.conj]

/-- Exact `F_7^n` `U^2 = ℓ^4` identity over `Z[ζ_7]` (exact Galois-norm factor = 3). -/
theorem f7_u2_eq_galois_l4 (n : Nat) (f : Nat → Int) :
    intFinSum (fun xi => Cyc7.galoisNorm (Cyc7.mul (hat7Int n f xi) (hat7Int n f xi))) (7 ^ n) =
      3 * (7 ^ n : Int) * U2_f7 n f := by
  have hp := f7_parseval_galoisNorm n (f7Corr n f)
  change intFinSum (fun xi => Cyc7.galoisNorm (hat7Int n (f7Corr n f) xi)) (7 ^ n) =
         3 * (7 ^ n : Int) * U2_f7 n f at hp
  rw [← hp]
  apply intFinSum_congr (7 ^ n)
  intro xi _
  rw [f7_corr_hat n xi f, Cyc7.galoisNorm_mul_conj_eq_sq]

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
        have hle_pre : intFinSum (fun i => w i * (intFinSum w k * v i)) j <=
                       intFinSum (fun i => w i * M) j :=
          intFinSum_mono j (fun i hi =>
            Int.mul_le_mul_of_nonneg_left
              (Int.le_of_lt (hall i (Nat.lt_trans hi hj)))
              (hw i (Nat.lt_trans hi hj)))
        by_cases hwj : 0 < w j
        · have hlast := Int.mul_lt_mul_of_pos_left (hall j hj) hwj
          omega
        · have hwj0 : w j = 0 := by
            have hwj_nn := hw j hj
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

/-- Exact `F_7^n` `U^2` inverse theorem over `Z[ζ_7]`:
    for every signed `f : Nat → Int` with `0 < L2_f7 n f`, there exists a character `γ < 7^n` with
    `U2_f7 n f <= galoisNorm (hat7Int n f γ) * L2_f7 n f`. -/
theorem f7_u2_inverse_exact (n : Nat) (f : Nat → Int) (hL2 : 0 < L2_f7 n f) :
    ∃ gam, gam < 7 ^ n ∧ U2_f7 n f <= Cyc7.galoisNorm (hat7Int n f gam) * L2_f7 n f := by
  have h3M_pos : (0 : Int) < 3 * (7 ^ n : Int) :=
    Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.pow_pos (n := n) (by omega : 0 < 7)))
  have hparse := f7_parseval_galoisNorm n f
  have hw_pos : 0 < intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam)) (7 ^ n) := by
    rw [hparse]
    exact Int.mul_pos h3M_pos hL2
  have hM : 3 * (7 ^ n : Int) * U2_f7 n f <=
            intFinSum (fun gam => Cyc7.galoisNorm (hat7Int n f gam) * Cyc7.galoisNorm (hat7Int n f gam)) (7 ^ n) := by
    rw [← f7_u2_eq_galois_l4 n f]
    exact intFinSum_mono (7 ^ n) (fun gam _ => Cyc7.galoisNorm_mul_self_le _)
  match int_weighted_max_exists
          (fun gam => Cyc7.galoisNorm (hat7Int n f gam))
          (fun gam => Cyc7.galoisNorm (hat7Int n f gam))
          (3 * (7 ^ n : Int) * U2_f7 n f) (7 ^ n)
          (fun gam _ => Cyc7.galoisNorm_nonneg _) hw_pos hM with
  | ⟨gam, hgam, hineq⟩ =>
    rw [hparse] at hineq
    refine ⟨gam, hgam, ?_⟩
    have hre : 3 * (7 ^ n : Int) * L2_f7 n f * Cyc7.galoisNorm (hat7Int n f gam) =
               3 * (7 ^ n : Int) * (Cyc7.galoisNorm (hat7Int n f gam) * L2_f7 n f) := by grind
    rw [hre] at hineq
    by_cases hle : U2_f7 n f <= Cyc7.galoisNorm (hat7Int n f gam) * L2_f7 n f
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left
        (by omega : Cyc7.galoisNorm (hat7Int n f gam) * L2_f7 n f < U2_f7 n f) h3M_pos
      omega

/-- General nonvacuity witness for `f7_u2_inverse_exact`: for every dimension `n : Nat`,
    the constant-1 function satisfies `0 < L2_f7 n f` and `0 < U2_f7 n f`. -/
theorem nonvacuity_f7_u2_inverse (n : Nat) :
    ∃ f : Nat → Int, 0 < L2_f7 n f ∧ 0 < U2_f7 n f := by
  have hsum_const : ∀ (c : Int) (k : Nat), intFinSum (fun _ => c) k = (k : Int) * c := by
    intro c k
    induction k with
    | zero => simp [intFinSum]
    | succ j ih =>
      simp only [intFinSum]
      rw [ih]
      have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hcast]
      grind
  have h7_pos : (0 : Int) < ((7 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (n := n) (by omega : 0 < 7))
  refine ⟨fun _ => 1, ?_, ?_⟩
  · unfold L2_f7
    have h1 := hsum_const 1 (7 ^ n)
    have h2 : intFinSum (fun _ => (1 : Int) * 1) (7 ^ n) = intFinSum (fun _ => (1 : Int)) (7 ^ n) :=
      intFinSum_congr (7 ^ n) (fun _ _ => by omega)
    rw [h2, h1]
    omega
  · unfold U2_f7 f7Corr
    have hcorr : intFinSum (fun _ => (1 : Int) * 1) (7 ^ n) = ((7 ^ n : Nat) : Int) := by
      have h1 := hsum_const 1 (7 ^ n)
      have h2 : intFinSum (fun _ => (1 : Int) * 1) (7 ^ n) = intFinSum (fun _ => (1 : Int)) (7 ^ n) :=
        intFinSum_congr (7 ^ n) (fun _ _ => by omega)
      rw [h2, h1]
      omega
    have hu2 : intFinSum (fun _ => intFinSum (fun _ => (1 : Int) * 1) (7 ^ n) *
                                   intFinSum (fun _ => (1 : Int) * 1) (7 ^ n)) (7 ^ n) =
               ((7 ^ n : Nat) : Int) * (((7 ^ n : Nat) : Int) * ((7 ^ n : Nat) : Int)) := by
      have h1 := hsum_const (((7 ^ n : Nat) : Int) * ((7 ^ n : Nat) : Int)) (7 ^ n)
      have h2 : intFinSum (fun _ => intFinSum (fun _ => (1 : Int) * 1) (7 ^ n) *
                                    intFinSum (fun _ => (1 : Int) * 1) (7 ^ n)) (7 ^ n) =
                intFinSum (fun _ => ((7 ^ n : Nat) : Int) * ((7 ^ n : Nat) : Int)) (7 ^ n) :=
        intFinSum_congr (7 ^ n) (fun _ _ => by rw [hcorr])
      rw [h2, h1]
    rw [hu2]
    exact Int.mul_pos h7_pos (Int.mul_pos h7_pos h7_pos)

/-- Exact `F_7^n` large-spectrum cardinality bound:
    `specCard7 n f eta * eta <= 3 * (7^n : Int) * L2_f7 n f`. -/
def specCard7 (n : Nat) (f : Nat → Int) (eta : Int) : Int :=
  intFinSum (fun gam => if eta <= Cyc7.galoisNorm (hat7Int n f gam) then 1 else 0) (7 ^ n)

theorem f7_large_spectrum_bound (n : Nat) (f : Nat → Int) (eta : Int) :
    specCard7 n f eta * eta <= 3 * (7 ^ n : Int) * L2_f7 n f := by
  rw [← f7_parseval_galoisNorm n f]
  unfold specCard7
  rw [← intFinSum_mul_right eta]
  apply intFinSum_mono (7 ^ n)
  intro gam _
  by_cases h : eta <= Cyc7.galoisNorm (hat7Int n f gam)
  · simp [h]
  · simp [h]
    exact Cyc7.galoisNorm_nonneg _

end Erdos142.F7CyclotomicZeta7
