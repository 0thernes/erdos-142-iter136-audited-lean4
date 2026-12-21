set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M039 — Exact `F_7^n` Bogolyubov Subspace Core over `Z[ζ_7]`

- **Original atlas filename:** `F7_Bogolyubov_SubspaceCore.lean`
- **Namespace:** `Erdos142.F7Bogolyubov`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract had no mathematical
defects in any of its 72 theorem statements (notably, unlike the earlier `F_5^n`
draft, `f7_bogolyubov_r4_lower_bound` already included the required hypothesis
`0 <= eta`), but failed Lean 4.36.0 Core compilation solely due to
proof-engineering and API issues (`conj_conj` closing early under `simp`,
rewrite ordering in `galoisNorm_mul_conj_eq_sq` and `f7_r4SumDiff_fourier`,
single-line `;` tactic sequencing after `by omega` / `by simp`, metavariable
inference in `intFinSum_pos_exists`, `c7FinSum_swap` zero-case rewrite mismatch,
nonlinear mod-7 product arithmetic in `f7Dot_add_right` and `f7Dot_neg_right`,
over-eager unfolding before `ihr` in `hatA7_zero`, and Lean 4.36.0's rename of
`Int.ofNat_pos` to `Int.natCast_pos`). All 72 original theorems are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core,
accompanied by supplementary theorems for `Cyc7.galoisNorm_ofInt`, the sharper
`((7^n : Int) - |A|)` Bogolyubov lower bound excluding the `γ = 0` mode
(`f7_bogolyubov_r4_lower_bound_sharp`), the non-positive-`eta` regime bound
(`f7_bogolyubov_r4_nonpos_eta`), and a concrete non-subspace,
non-coset-union `F_7^2` non-vacuity witness (`nonvacuity_f7_bogolyubov`,
`|A| = 41`, `eta = 10`, nonzero `x = 7 = (0, 1) ∈ Ann(Spec_10(A))`).

**Exact formal boundary:** This module unconditionally machine-checks, for all
`n : Nat` and arbitrary indicator sets `A : Nat → Bool` on `F_7^n`, (1) exact
`Z[ζ_7]` ring, conjugation, trace, and Galois-2 (`σ_2 : ζ_7 ↦ ζ_7^2`) identities,
21-square non-negativity of `galoisNorm`, `galoisNorm(u^2) <= galoisNorm(u)^2`,
and the root-of-unity trace lower bound
`-2 * galoisNorm u <= tr (u * conj u * ζ_7^r)`; (2) base-7 group operations,
character orthogonality, Galois-norm Parseval (`factor = 3`), and the exact
4-fold sum-difference Fourier identity on `F_7^n`; and (3) annihilator subspace
closure (`0`, addition, negation), the Parseval large-spectrum bound
`specCard7 n A eta * eta <= 3 * 7^n * |A|`, the exact constant-1 Bogolyubov
lower bound `|A|^4 - eta * 7^n * |A| <= 7^n * r4SumDiff7 n A x` (and its
sharper `7^n - |A|` form), and explicit 4-tuple containment
`Ann(Spec_eta(A)) ⊆ A + A - A - A` whenever `0 <= eta`, `0 < |A|`, and
`eta * 7^n < |A|^3`. This formalizes the classical Fourier-analytic Bogolyubov
(1939) annihilator-subspace lemma over `F_7^n`; it does not prove a
codimension-to-cardinality lower bound for `Ann(Spec_eta(A))`, Sanders'
quasi-polynomial Bogolyubov-Ruzsa theorem, or any asymptotic bound on `r_k(N)`.
-/

namespace Erdos142.F7Bogolyubov

/-! ### Part 1: Exact 7th Cyclotomic Ring `Z[ζ_7]` & Trace Lower Bound -/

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
  simp [galoisNorm, ofInt, mul, conj]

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

theorem galoisNorm_mul_conj_eq_sq (u : Cyc7) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj, mul_assoc, ← mul_assoc (conj u) (conj u) u,
        mul_comm (mul (conj u) (conj u)) u, ← mul_assoc]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc7) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = 2 * galoisNorm (mul u (galois2 u)) := by
    cases u; unfold galoisNorm mul conj galois2; dsimp only; grind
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
  dsimp only at h1
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (6 * r), ← zetaPow_mod (7 - r % 7)]
  have hm : (7 - r % 7) % 7 = (6 * r) % 7 := by omega
  rw [hm]

theorem tr_mul_conj_zeta_lb (u : Cyc7) (r : Nat) :
    -2 * galoisNorm u <= tr (mul (mul u (conj u)) (zetaPow r)) := by
  have hnn : 0 <= 2 * galoisNorm (mul u (add one (zetaPow r))) := by
    have hgn := galoisNorm_nonneg (mul u (add one (zetaPow r)))
    omega
  have hr : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by
    omega
  have hid : 2 * galoisNorm (mul u (add one (zetaPow r))) =
             4 * galoisNorm u + 2 * tr (mul (mul u (conj u)) (zetaPow r)) := by
    cases u
    unfold zetaPow
    match hr with
    | Or.inl h0 => rw [h0]; unfold galoisNorm tr add mul conj one; dsimp only; grind
    | Or.inr (Or.inl h1) => rw [h1]; unfold galoisNorm tr add mul conj one z1; dsimp only; grind
    | Or.inr (Or.inr (Or.inl h2)) => rw [h2]; unfold galoisNorm tr add mul conj one z2; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => rw [h3]; unfold galoisNorm tr add mul conj one z3; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))) => rw [h4]; unfold galoisNorm tr add mul conj one z4; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) => rw [h5]; unfold galoisNorm tr add mul conj one z5; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) => rw [h6]; unfold galoisNorm tr add mul conj one z6; dsimp only; grind
  omega

end Cyc7

/-! ### Part 2: Finite Sums, Base-7 Group `F_7^n` & Set Parseval (Factor 3) -/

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

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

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

theorem intFinSum_pos_exists {f : Nat → Int} :
    ∀ k, 0 < intFinSum f k → ∃ i, i < k ∧ 0 < f i
  | 0, h => by simp [intFinSum] at h
  | k + 1, h => by
    simp only [intFinSum] at h
    by_cases hk : 0 < f k
    · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · have hprev : 0 < intFinSum f k := by omega
      match intFinSum_pos_exists k hprev with
      | ⟨i, hi, hpos⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hpos⟩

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

theorem f7Dot_comm : ∀ n a x, f7Dot n a x = f7Dot n x a
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Dot]
    rw [f7Dot_comm n (a / 7) (x / 7), Nat.mul_comm (a % 7) (x % 7)]

theorem f7Dot_zero_left : ∀ n x, f7Dot n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by simp [f7Dot, f7Dot_zero_left n (x / 7)]

theorem f7Dot_zero_right (n a : Nat) : f7Dot n a 0 = 0 := by
  rw [f7Dot_comm, f7Dot_zero_left]

private theorem mod7_mul_add_mod : ∀ a x y : Fin 7,
    (a.val * ((x.val + y.val) % 7)) % 7 = (a.val * x.val + a.val * y.val) % 7 := by
  decide

private theorem mod7_mul_neg_mod : ∀ a x : Fin 7,
    (a.val * ((7 - x.val) % 7)) % 7 = (6 * (a.val * x.val)) % 7 := by
  decide

theorem f7Dot_add_right : ∀ n a x y, f7Dot n a (f7Add n x y) = (f7Dot n a x + f7Dot n a y) % 7
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f7Add, f7Dot]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    have hd : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) / 7 = f7Add n (x / 7) (y / 7) := by omega
    rw [hm, hd, f7Dot_add_right n (a / 7) (x / 7) (y / 7)]
    have hmul := mod7_mul_add_mod ⟨a % 7, Nat.mod_lt a (by omega)⟩
      ⟨x % 7, Nat.mod_lt x (by omega)⟩ ⟨y % 7, Nat.mod_lt y (by omega)⟩
    dsimp only at hmul
    omega

theorem f7Dot_neg_right : ∀ n a x, f7Dot n a (f7Neg n x) = (6 * f7Dot n a x) % 7
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f7Neg, f7Dot]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Dot_neg_right n (a / 7) (x / 7)]
    have hmul := mod7_mul_neg_mod ⟨a % 7, Nat.mod_lt a (by omega)⟩
      ⟨x % 7, Nat.mod_lt x (by omega)⟩
    dsimp only at hmul
    omega

theorem chi7_comm (n a x : Nat) : chi7 n a x = chi7 n x a := by
  unfold chi7; rw [f7Dot_comm]

theorem chi7_zero_left (n x : Nat) : chi7 n 0 x = Cyc7.one := by
  unfold chi7; rw [f7Dot_zero_left]; rfl

theorem chi7_add_right (n a x y : Nat) : chi7 n a (f7Add n x y) = Cyc7.mul (chi7 n a x) (chi7 n a y) := by
  unfold chi7; rw [f7Dot_add_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]

theorem chi7_conj (n a x : Nat) : Cyc7.conj (chi7 n a x) = chi7 n a (f7Neg n x) := by
  unfold chi7; rw [f7Dot_neg_right, Cyc7.zetaPow_mod, Cyc7.zetaPow_conj]

theorem chi7_sub_right (n a x y : Nat) : chi7 n a (f7Sub n x y) = Cyc7.mul (chi7 n a x) (Cyc7.conj (chi7 n a y)) := by
  rw [f7Sub, chi7_add_right, chi7_conj]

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
          rw [Int.pow_succ]; grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc7.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc7.zero_mul]

def setCard7 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (7 ^ n)

def hatA7 (n : Nat) (A : Nat → Bool) (gam : Nat) : Cyc7 :=
  c7FinSum (fun x => if A x then chi7 n gam x else Cyc7.zero) (7 ^ n)

theorem hatA7_zero (n : Nat) (A : Nat → Bool) : hatA7 n A 0 = Cyc7.ofInt (setCard7 n A) := by
  unfold hatA7 setCard7
  have haux : ∀ k, c7FinSum (fun x => if A x then chi7 n 0 x else Cyc7.zero) k =
                   Cyc7.ofInt (intFinSum (fun x => indInt (A x)) k) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ihr =>
      simp only [c7FinSum, intFinSum]
      rw [ihr, chi7_zero_left]
      cases A r <;> simp [indInt, Cyc7.ofInt, Cyc7.add, Cyc7.one, Cyc7.zero]
  exact haux (7 ^ n)

theorem f7_parseval_set (n : Nat) (A : Nat → Bool) :
    intFinSum (fun gam => Cyc7.galoisNorm (hatA7 n A gam)) (7 ^ n) = 3 * (7 ^ n : Int) * setCard7 n A := by
  let M := 7 ^ n
  have hpl : c7FinSum (fun gam => Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))) M =
             Cyc7.ofInt ((7 ^ n : Int) * setCard7 n A) := by
    have hexp : ∀ gam, gam < M →
        Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam)) =
        c7FinSum (fun x => c7FinSum (fun y => if A x && A y then chi7 n gam (f7Sub n x y) else Cyc7.zero) M) M := by
      intro gam _
      unfold hatA7
      rw [c7FinSum_conj, ← c7FinSum_mul_right]
      apply c7FinSum_congr M
      intro x _
      rw [← c7FinSum_mul_left]
      apply c7FinSum_congr M
      intro y _
      have hcz : Cyc7.conj Cyc7.zero = Cyc7.zero := rfl
      cases A x <;> cases A y <;> simp [hcz, Cyc7.mul_zero, Cyc7.zero_mul, chi7_sub_right]
    rw [c7FinSum_congr M hexp, c7FinSum_swap]
    have hsw : ∀ x, x < M →
        c7FinSum (fun gam => c7FinSum (fun y => if A x && A y then chi7 n gam (f7Sub n x y) else Cyc7.zero) M) M =
        c7FinSum (fun y => c7FinSum (fun gam => if A x && A y then chi7 n gam (f7Sub n x y) else Cyc7.zero) M) M :=
      fun x _ => c7FinSum_swap _ M M
    rw [c7FinSum_congr M hsw]
    have hdiag : ∀ x, x < M →
        c7FinSum (fun y => c7FinSum (fun gam => if A x && A y then chi7 n gam (f7Sub n x y) else Cyc7.zero) M) M =
        if A x then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero := by
      intro x hx
      have hy_e : ∀ y, y < M →
          c7FinSum (fun gam => if A x && A y then chi7 n gam (f7Sub n x y) else Cyc7.zero) M =
          if y = x then (if A x then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero) else Cyc7.zero := by
        intro y hy
        cases hAx : A x
        · simp [c7FinSum_zero]
        · cases hAy : A y
          · by_cases heq : y = x
            · subst heq; rw [hAx] at hAy; contradiction
            · simp [heq, c7FinSum_zero]
          · simp only [Bool.and_self, ite_true]
            have hc : ∀ gam, gam < M → chi7 n gam (f7Sub n x y) = chi7 n (f7Sub n x y) gam :=
              fun gam _ => chi7_comm n gam _
            rw [c7FinSum_congr M hc, chi7_sum_single n (f7Sub n x y) (f7Add_lt n _ _)]
            by_cases heq : y = x
            · have hz0 := (f7Sub_eq_zero_iff n x y hx hy).mpr heq.symm
              rw [hz0]
              simp [heq]
            · have hnz : f7Sub n x y ≠ 0 := fun h0 => heq ((f7Sub_eq_zero_iff n x y hx hy).mp h0).symm
              simp [heq, hnz]
      rw [c7FinSum_congr M hy_e,
          c7FinSum_indicator (fun _ => if A x then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero) x M hx]
    rw [c7FinSum_congr M hdiag]
    unfold setCard7
    have hfin : ∀ k, c7FinSum (fun x => if A x then Cyc7.ofInt (7 ^ n : Int) else Cyc7.zero) k =
                     Cyc7.ofInt ((7 ^ n : Int) * intFinSum (fun x => indInt (A x)) k) := by
      intro k
      induction k with
      | zero => simp [c7FinSum, intFinSum, Cyc7.ofInt, Cyc7.zero]
      | succ r ihr =>
        simp only [c7FinSum, intFinSum, ihr]
        cases A r <;> simp [indInt, Cyc7.ofInt, Cyc7.add, Cyc7.zero] <;> grind
    exact hfin M
  have htr := congrArg Cyc7.tr hpl
  rw [c7FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc7.tr (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam)))) M =
            2 * intFinSum (fun gam => Cyc7.galoisNorm (hatA7 n A gam)) M := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro gam _
    exact Cyc7.tr_mul_conj_eq_2gnorm _
  rw [hl] at htr
  simp [Cyc7.ofInt, Cyc7.tr] at htr
  dsimp only [M] at htr
  have h6r : 6 * ((7 ^ n : Int) * setCard7 n A) = 2 * (3 * (7 ^ n : Int) * setCard7 n A) := by grind
  rw [h6r] at htr
  omega

/-! ### Part 3: Exact 4-Fold Sum-Difference Representation Count & Bogolyubov Subspace Theorem on `F_7^n` -/

def r4SumDiff7 (n : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun a3 => intFinSum (fun a4 =>
    if A a1 && A a2 && A a3 && A a4 && decide (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x) then 1 else 0)
    (7 ^ n)) (7 ^ n)) (7 ^ n)) (7 ^ n)

theorem f7_r4SumDiff_fourier (n x : Nat) (A : Nat → Bool) (hx : x < 7 ^ n) :
    6 * (7 ^ n : Int) * r4SumDiff7 n A x =
      intFinSum (fun gam =>
        let w := Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))
        Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n gam x)))) (7 ^ n) := by
  let M := 7 ^ n
  let term : Nat → Nat → Nat → Nat → Nat → Cyc7 := fun gam a1 a2 a3 a4 =>
    if A a1 && A a2 && A a3 && A a4 then
      chi7 n gam (f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x)
    else Cyc7.zero
  have hc7_eq :
      c7FinSum (fun gam =>
        let w := Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))
        Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n gam x))) M =
      Cyc7.ofInt ((7 ^ n : Int) * r4SumDiff7 n A x) := by
    have hexp : ∀ gam, gam < M →
        Cyc7.mul (Cyc7.mul (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam)))
                           (Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))))
                 (Cyc7.conj (chi7 n gam x)) =
        c7FinSum (fun a1 => c7FinSum (fun a2 => c7FinSum (fun a3 => c7FinSum (fun a4 =>
          term gam a1 a2 a3 a4) M) M) M) M := by
      intro gam _
      let g : Nat → Cyc7 := fun a => if A a then chi7 n gam a else Cyc7.zero
      have h4m : ∀ x1 y1 x2 y2 : Cyc7,
          Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2) = Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by
        intro x1 y1 x2 y2
        rw [Cyc7.mul_assoc, ← Cyc7.mul_assoc y1 x2 y2, Cyc7.mul_comm y1 x2,
            Cyc7.mul_assoc x2 y1 y2, ← Cyc7.mul_assoc]
      change Cyc7.mul (Cyc7.mul (Cyc7.mul (c7FinSum g M) (Cyc7.conj (c7FinSum g M)))
                                (Cyc7.mul (c7FinSum g M) (Cyc7.conj (c7FinSum g M)))) (Cyc7.conj (chi7 n gam x)) = _
      rw [h4m (c7FinSum g M) _ (c7FinSum g M) _, c7FinSum_conj,
          ← c7FinSum_mul_right, ← c7FinSum_mul_right, ← c7FinSum_mul_right]
      have h1 : ∀ a1, a1 < M →
          Cyc7.mul (Cyc7.mul (Cyc7.mul (g a1) (c7FinSum g M))
                             (Cyc7.mul (c7FinSum (fun a => Cyc7.conj (g a)) M)
                                       (c7FinSum (fun a => Cyc7.conj (g a)) M)))
                   (Cyc7.conj (chi7 n gam x)) =
          c7FinSum (fun a2 => c7FinSum (fun a3 => c7FinSum (fun a4 => term gam a1 a2 a3 a4) M) M) M := by
        intro a1 _
        rw [← c7FinSum_mul_left, ← c7FinSum_mul_right, ← c7FinSum_mul_right]
        apply c7FinSum_congr M; intro a2 _
        rw [← c7FinSum_mul_right, ← c7FinSum_mul_left, ← c7FinSum_mul_right]
        apply c7FinSum_congr M; intro a3 _
        rw [← c7FinSum_mul_left, ← c7FinSum_mul_left, ← c7FinSum_mul_right]
        apply c7FinSum_congr M; intro a4 _
        unfold g term
        have hcz : Cyc7.conj Cyc7.zero = Cyc7.zero := rfl
        cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;>
          simp [hcz, Cyc7.mul_zero, Cyc7.zero_mul]
        rw [chi7_sub_right, chi7_sub_right, chi7_add_right, chi7_add_right, Cyc7.conj_mul]
      exact c7FinSum_congr M h1
    rw [c7FinSum_congr M hexp, c7FinSum_swap]
    have hsw : ∀ a1, a1 < M →
        c7FinSum (fun gam => c7FinSum (fun a2 => c7FinSum (fun a3 => c7FinSum (fun a4 => term gam a1 a2 a3 a4) M) M) M) M =
        c7FinSum (fun a2 => c7FinSum (fun a3 => c7FinSum (fun a4 => c7FinSum (fun gam => term gam a1 a2 a3 a4) M) M) M) M := by
      intro a1 _
      rw [c7FinSum_swap]
      apply c7FinSum_congr M; intro a2 _
      rw [c7FinSum_swap]
      apply c7FinSum_congr M; intro a3 _
      rw [c7FinSum_swap]
    rw [c7FinSum_congr M hsw]
    have hinner : ∀ a1 a2 a3 a4, a1 < M → a2 < M → a3 < M → a4 < M →
        c7FinSum (fun gam => term gam a1 a2 a3 a4) M =
        Cyc7.ofInt ((7 ^ n : Int) * (if A a1 && A a2 && A a3 && A a4 && decide (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x) then 1 else 0)) := by
      intro a1 a2 a3 a4 _ _ _ _
      cases hA : (A a1 && A a2 && A a3 && A a4)
      · unfold term
        simp only [hA, Bool.false_eq_true, ite_false, Bool.false_and]
        rw [c7FinSum_zero]
        rfl
      · unfold term
        simp only [hA, ite_true, Bool.true_and]
        have hc : ∀ gam, gam < M → chi7 n gam (f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x) =
                  chi7 n (f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x) gam :=
          fun gam _ => chi7_comm n gam _
        dsimp only [M]
        have hsub_lt : f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x < 7 ^ n := f7Add_lt n _ _
        rw [c7FinSum_congr (7 ^ n) hc, chi7_sum_single n _ hsub_lt]
        by_cases heq : f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x
        · have hz0 : f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x = 0 :=
            (f7Sub_eq_zero_iff n _ x (f7Add_lt n _ _) hx).mpr heq
          rw [hz0]
          simp [heq]
        · have hnz : f7Sub n (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4)) x ≠ 0 :=
            fun h0 => heq ((f7Sub_eq_zero_iff n _ x (f7Add_lt n _ _) hx).mp h0)
          simp [heq, hnz, Cyc7.ofInt, Cyc7.zero]
    have hpull : ∀ (F : Nat → Int) k, c7FinSum (fun i => Cyc7.ofInt (F i)) k = Cyc7.ofInt (intFinSum F k) := by
      intro F k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c7FinSum, intFinSum]
        rw [ihr]
        simp [Cyc7.ofInt, Cyc7.add]
    have h4e : c7FinSum (fun a1 => c7FinSum (fun a2 => c7FinSum (fun a3 => c7FinSum (fun a4 =>
                 c7FinSum (fun gam => term gam a1 a2 a3 a4) M) M) M) M) M =
               Cyc7.ofInt (intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun a3 => intFinSum (fun a4 =>
                 (7 ^ n : Int) * (if A a1 && A a2 && A a3 && A a4 && decide (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x) then 1 else 0)) M) M) M) M) := by
      rw [← hpull]; apply c7FinSum_congr M; intro a1 h1
      rw [← hpull]; apply c7FinSum_congr M; intro a2 h2
      rw [← hpull]; apply c7FinSum_congr M; intro a3 h3
      rw [← hpull]; apply c7FinSum_congr M; intro a4 h4
      exact hinner a1 a2 a3 a4 h1 h2 h3 h4
    rw [h4e]; congr 1; unfold r4SumDiff7
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a1 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a2 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a3 _
    rw [← intFinSum_mul_left]
  have htr := congrArg Cyc7.tr hc7_eq
  rw [c7FinSum_tr] at htr
  have htr_rhs : Cyc7.tr (Cyc7.ofInt ((7 ^ n : Int) * r4SumDiff7 n A x)) = 6 * (7 ^ n : Int) * r4SumDiff7 n A x := by
    simp [Cyc7.ofInt, Cyc7.tr]; grind
  rw [htr_rhs] at htr
  dsimp only [M] at htr
  exact htr.symm

def inLargeSpec7 (n : Nat) (A : Nat → Bool) (eta : Int) (gam : Nat) : Prop :=
  eta <= Cyc7.galoisNorm (hatA7 n A gam)

def specCard7 (n : Nat) (A : Nat → Bool) (eta : Int) : Int :=
  intFinSum (fun gam => if eta <= Cyc7.galoisNorm (hatA7 n A gam) then 1 else 0) (7 ^ n)

def inAnnihilator7 (n : Nat) (A : Nat → Bool) (eta : Int) (x : Nat) : Prop :=
  ∀ gam, gam < 7 ^ n → inLargeSpec7 n A eta gam → f7Dot n gam x = 0

theorem inAnnihilator7_zero (n : Nat) (A : Nat → Bool) (eta : Int) : inAnnihilator7 n A eta 0 :=
  fun gam _ _ => f7Dot_zero_right n gam

theorem inAnnihilator7_add (n : Nat) (A : Nat → Bool) (eta : Int) (x y : Nat)
    (hx : inAnnihilator7 n A eta x) (hy : inAnnihilator7 n A eta y) : inAnnihilator7 n A eta (f7Add n x y) := by
  intro gam hgam hspec
  rw [f7Dot_add_right, hx gam hgam hspec, hy gam hgam hspec]

theorem inAnnihilator7_neg (n : Nat) (A : Nat → Bool) (eta : Int) (x : Nat)
    (hx : inAnnihilator7 n A eta x) : inAnnihilator7 n A eta (f7Neg n x) := by
  intro gam hgam hspec
  rw [f7Dot_neg_right, hx gam hgam hspec]

theorem f7_large_spectrum_bound (n : Nat) (A : Nat → Bool) (eta : Int) :
    specCard7 n A eta * eta <= 3 * (7 ^ n : Int) * setCard7 n A := by
  rw [← f7_parseval_set n A]
  unfold specCard7
  rw [← intFinSum_mul_right eta]
  apply intFinSum_mono (7 ^ n)
  intro gam _
  by_cases h : eta <= Cyc7.galoisNorm (hatA7 n A gam)
  · simp [h]
  · simp [h]
    exact Cyc7.galoisNorm_nonneg _

/-- **SHARP BOGOLYUBOV LOWER BOUND ON `F_7^n` (EXCLUDING `γ = 0` FROM THE PARSEVAL ERROR)**:
    `(a^4) - eta * (7^n - a) * a <= 7^n * r4SumDiff7 n A x` for all `x ∈ Ann(Spec_η(A))`
    and `0 <= eta`. Attains exact equality when `A = F_7^n`. -/
theorem f7_bogolyubov_r4_lower_bound_sharp (n x : Nat) (A : Nat → Bool) (eta : Int)
    (heta : 0 <= eta) (hx : x < 7 ^ n) (hV : inAnnihilator7 n A eta x) :
    let a := setCard7 n A
    (a * a) * (a * a) - eta * ((7 ^ n : Int) - a) * a <= (7 ^ n : Int) * r4SumDiff7 n A x := by
  dsimp only
  let a := setCard7 n A
  have hfour := f7_r4SumDiff_fourier n x A hx
  have hhat0 : hatA7 n A 0 = Cyc7.ofInt a := hatA7_zero n A
  have hgn0 : Cyc7.galoisNorm (hatA7 n A 0) = 3 * (a * a) := by
    rw [hhat0, Cyc7.galoisNorm_ofInt]
  have hpt : ∀ gam, gam < 7 ^ n →
      (if gam = 0 then 6 * ((a * a) * (a * a)) + 2 * eta * Cyc7.galoisNorm (hatA7 n A 0) else 0) +
      (-(2 * eta)) * Cyc7.galoisNorm (hatA7 n A gam) <=
      let w := Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))
      Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n gam x))) := by
    intro gam hgam
    dsimp only
    let h := hatA7 n A gam
    let w := Cyc7.mul h (Cyc7.conj h)
    have hw_conj : Cyc7.conj w = w := by
      unfold w; rw [Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
    have hgn_nn : 0 <= Cyc7.galoisNorm h := Cyc7.galoisNorm_nonneg h
    by_cases h0 : gam = 0
    · subst h0
      have hterm0 : Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n 0 x))) = 6 * ((a * a) * (a * a)) := by
        unfold w h
        rw [hhat0, chi7_zero_left]
        simp [Cyc7.ofInt, Cyc7.conj, Cyc7.mul, Cyc7.tr, Cyc7.one]
      rw [hterm0]
      simp only [ite_true]
      have hcancel : (-(2 * eta)) * Cyc7.galoisNorm (hatA7 n A 0) = -(2 * eta * Cyc7.galoisNorm (hatA7 n A 0)) := by
        grind
      omega
    · simp only [h0, ite_false, Int.zero_add]
      by_cases hspec : inLargeSpec7 n A eta gam
      · have hdot0 : f7Dot n gam x = 0 := hV gam hgam hspec
        have hchi1 : Cyc7.conj (chi7 n gam x) = Cyc7.one := by
          unfold chi7; rw [hdot0]; rfl
        have htr_nn : 0 <= Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n gam x))) := by
          rw [hchi1, Cyc7.mul_one]
          have hww : Cyc7.mul w w = Cyc7.mul w (Cyc7.conj w) := by rw [hw_conj]
          rw [hww, Cyc7.tr_mul_conj_eq_2gnorm]
          have hgnw := Cyc7.galoisNorm_nonneg w
          omega
        have hprod_nn : 0 <= eta * Cyc7.galoisNorm h := Int.mul_nonneg heta hgn_nn
        have hre : (-(2 * eta)) * Cyc7.galoisNorm h = -2 * (eta * Cyc7.galoisNorm h) := by grind
        dsimp only [w, h] at htr_nn hprod_nn hre
        omega
      · have hlt : Cyc7.galoisNorm h < eta := by
          unfold inLargeSpec7 at hspec
          change ¬ (eta <= Cyc7.galoisNorm h) at hspec
          omega
        have hzeta : Cyc7.conj (chi7 n gam x) = Cyc7.zetaPow (6 * f7Dot n gam x) := by
          unfold chi7; exact Cyc7.zetaPow_conj _
        rw [hzeta]
        have hlb1 : -2 * Cyc7.galoisNorm w <=
            Cyc7.tr (Cyc7.mul (Cyc7.mul w (Cyc7.conj w)) (Cyc7.zetaPow (6 * f7Dot n gam x))) :=
          Cyc7.tr_mul_conj_zeta_lb w (6 * f7Dot n gam x)
        rw [hw_conj] at hlb1
        have hgn_w : Cyc7.galoisNorm w <= Cyc7.galoisNorm h * Cyc7.galoisNorm h := by
          unfold w; rw [Cyc7.galoisNorm_mul_conj_eq_sq]; exact Cyc7.galoisNorm_mul_self_le h
        have hmul_eta : Cyc7.galoisNorm h * Cyc7.galoisNorm h <= eta * Cyc7.galoisNorm h :=
          Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) hgn_nn
        have hre : (-(2 * eta)) * Cyc7.galoisNorm h = -2 * (eta * Cyc7.galoisNorm h) := by grind
        dsimp only [w, h] at hlb1 hgn_w hmul_eta hre
        omega
  have hsum := intFinSum_mono (7 ^ n) hpt
  rw [intFinSum_add,
      intFinSum_indicator (fun _ => 6 * ((a * a) * (a * a)) + 2 * eta * Cyc7.galoisNorm (hatA7 n A 0)) 0 (7 ^ n) (Nat.pow_pos (by omega)),
      intFinSum_mul_left, f7_parseval_set n A, hgn0, ← hfour] at hsum
  have hid :
      6 * ((a * a) * (a * a)) + 2 * eta * (3 * (a * a)) + (-(2 * eta)) * (3 * (7 ^ n : Int) * a) =
      6 * ((a * a) * (a * a) - eta * ((7 ^ n : Int) - a) * a) := by grind
  have h6r : 6 * (7 ^ n : Int) * r4SumDiff7 n A x = 6 * ((7 ^ n : Int) * r4SumDiff7 n A x) := by grind
  rw [hid, h6r] at hsum
  dsimp only [a] at hsum
  omega

/-- **MAIN M04 THEOREM 1 (EXACT SHARP CONSTANT-1 BOGOLYUBOV LOWER BOUND ON `F_7^n`)**:
    `(7^n : Int) * r4SumDiff7 n A x >= |A|^4 - eta * (7^n : Int) * |A|` for ALL `x ∈ Ann(Spec_η(A))`! -/
theorem f7_bogolyubov_r4_lower_bound (n x : Nat) (A : Nat → Bool) (eta : Int)
    (heta : 0 <= eta) (hx : x < 7 ^ n) (hV : inAnnihilator7 n A eta x) :
    let a := setCard7 n A
    (a * a) * (a * a) - eta * (7 ^ n : Int) * a <= (7 ^ n : Int) * r4SumDiff7 n A x := by
  dsimp only
  let a := setCard7 n A
  have hsharp := f7_bogolyubov_r4_lower_bound_sharp n x A eta heta hx hV
  dsimp only at hsharp
  have hnn : 0 <= eta * (a * a) := Int.mul_nonneg heta (Cyc7.int_sq_nonneg a)
  have hid : (a * a) * (a * a) - eta * ((7 ^ n : Int) - a) * a =
             (a * a) * (a * a) - eta * (7 ^ n : Int) * a + eta * (a * a) := by grind
  dsimp only [a] at hnn hid
  rw [hid] at hsharp
  omega

/-- **NON-POSITIVE `eta` REGIME**:
    When `eta <= 0`, every frequency lies in `Spec_η(A)`, so `x ∈ Ann(Spec_η(A))`
    makes every Fourier mode non-negative and yields `|A|^4 <= 7^n * r4SumDiff7 n A x`. -/
theorem f7_bogolyubov_r4_nonpos_eta (n x : Nat) (A : Nat → Bool) (eta : Int)
    (heta : eta <= 0) (hx : x < 7 ^ n) (hV : inAnnihilator7 n A eta x) :
    let a := setCard7 n A
    (a * a) * (a * a) <= (7 ^ n : Int) * r4SumDiff7 n A x := by
  dsimp only
  let a := setCard7 n A
  have hfour := f7_r4SumDiff_fourier n x A hx
  have hpt : ∀ gam, gam < 7 ^ n →
      (if gam = 0 then 6 * ((a * a) * (a * a)) else 0) <=
      let w := Cyc7.mul (hatA7 n A gam) (Cyc7.conj (hatA7 n A gam))
      Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n gam x))) := by
    intro gam hgam
    dsimp only
    let h := hatA7 n A gam
    let w := Cyc7.mul h (Cyc7.conj h)
    have hw_conj : Cyc7.conj w = w := by
      unfold w; rw [Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.mul_comm]
    by_cases h0 : gam = 0
    · subst h0
      have hterm0 : Cyc7.tr (Cyc7.mul (Cyc7.mul w w) (Cyc7.conj (chi7 n 0 x))) = 6 * ((a * a) * (a * a)) := by
        unfold w h
        rw [hatA7_zero n A, chi7_zero_left]
        simp [Cyc7.ofInt, Cyc7.conj, Cyc7.mul, Cyc7.tr, Cyc7.one]
        rfl
      dsimp only [w, h] at hterm0
      rw [hterm0]
      simp
    · simp only [h0, ite_false]
      have hspec : inLargeSpec7 n A eta gam := by
        unfold inLargeSpec7
        have hnn := Cyc7.galoisNorm_nonneg (hatA7 n A gam)
        omega
      have hdot0 : f7Dot n gam x = 0 := hV gam hgam hspec
      have hconj1 : Cyc7.conj (chi7 n gam x) = Cyc7.one := by
        unfold chi7; rw [hdot0]; rfl
      rw [hconj1, Cyc7.mul_one]
      have hww : Cyc7.mul w w = Cyc7.mul w (Cyc7.conj w) := by rw [hw_conj]
      rw [hww, Cyc7.tr_mul_conj_eq_2gnorm]
      have hgnw := Cyc7.galoisNorm_nonneg w
      omega
  have hsum := intFinSum_mono (7 ^ n) hpt
  rw [intFinSum_indicator (fun _ => 6 * ((a * a) * (a * a))) 0 (7 ^ n) (Nat.pow_pos (by omega)), ← hfour] at hsum
  have h6r : 6 * (7 ^ n : Int) * r4SumDiff7 n A x = 6 * ((7 ^ n : Int) * r4SumDiff7 n A x) := by grind
  rw [h6r] at hsum
  dsimp only [a] at hsum
  omega

theorem exists_rep_of_r4SumDiff7_pos (n x : Nat) (A : Nat → Bool) (hpos : 0 < r4SumDiff7 n A x) :
    ∃ a1 a2 a3 a4, a1 < 7 ^ n ∧ a2 < 7 ^ n ∧ a3 < 7 ^ n ∧ a4 < 7 ^ n ∧
      A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
      f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x := by
  unfold r4SumDiff7 at hpos
  obtain ⟨a1, h1, hp1⟩ := intFinSum_pos_exists (7 ^ n) hpos
  obtain ⟨a2, h2, hp2⟩ := intFinSum_pos_exists (7 ^ n) hp1
  obtain ⟨a3, h3, hp3⟩ := intFinSum_pos_exists (7 ^ n) hp2
  obtain ⟨a4, h4, hp4⟩ := intFinSum_pos_exists (7 ^ n) hp3
  have hcond : (A a1 && A a2 && A a3 && A a4 && decide (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x)) = true := by
    cases hc : (A a1 && A a2 && A a3 && A a4 && decide (f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x))
    · simp [hc] at hp4
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨a1, a2, a3, a4, h1, h2, h3, h4, hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩

/-- **MAIN M04 THEOREM 2 (EXACT BOGOLYUBOV SUBSPACE INCLUSION `Ann(Spec_η(A)) ⊆ A + A - A - A` ON `F_7^n`)**: -/
theorem f7_bogolyubov_subspace_inclusion (n x : Nat) (A : Nat → Bool) (eta : Int)
    (heta : 0 <= eta) (hA : 0 < setCard7 n A)
    (hthresh : eta * (7 ^ n : Int) < setCard7 n A * setCard7 n A * setCard7 n A)
    (hx : x < 7 ^ n) (hV : inAnnihilator7 n A eta x) :
    ∃ a1 a2 a3 a4, a1 < 7 ^ n ∧ a2 < 7 ^ n ∧ a3 < 7 ^ n ∧ a4 < 7 ^ n ∧
      A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
      f7Sub n (f7Add n a1 a2) (f7Add n a3 a4) = x := by
  have hlb := f7_bogolyubov_r4_lower_bound n x A eta heta hx hV
  dsimp only at hlb
  have hpos_num : 0 < (setCard7 n A * setCard7 n A) * (setCard7 n A * setCard7 n A) - eta * (7 ^ n : Int) * setCard7 n A := by
    have hm := Int.mul_lt_mul_of_pos_right hthresh hA
    have hre : setCard7 n A * setCard7 n A * setCard7 n A * setCard7 n A =
               (setCard7 n A * setCard7 n A) * (setCard7 n A * setCard7 n A) := by grind
    omega
  have hM_pos : (0 : Int) < (7 ^ n : Int) := by
    have h := Int.natCast_pos.mpr (Nat.pow_pos (by omega : 0 < 7) (n := n))
    simpa using h
  have hr4_pos : 0 < r4SumDiff7 n A x := by
    by_cases hle : r4SumDiff7 n A x <= 0
    · exfalso
      have hm := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hM_pos) hle
      omega
    · omega
  exact exists_rep_of_r4SumDiff7_pos n x A hr4_pos

/-! ### Part 4: Concrete Non-Subspace Non-Vacuity Witness on `F_7^2` -/

/-- Concrete non-subspace, non-coset-union witness set in `F_7^2`:
    `A = {(d0, d1) ∈ F_7^2 : d0 ∈ {0, 1, 2, 3, 4, 5}} \ {(0, 0)}` of cardinality 41. -/
def witnessA2 (x : Nat) : Bool := (x % 7 != 6) && (x != 0)

theorem witnessA2_card : setCard7 2 witnessA2 = 41 := by decide

private theorem chi7_sum_nonzero_1d :
    ∀ d : Fin 7, d.val ≠ 0 →
      c7FinSum (fun q => if q != 0 then Cyc7.zetaPow (d.val * q) else Cyc7.zero) 7 = Cyc7.ofInt (-1) := by
  decide

theorem witnessA2_hat_off_axis (gam : Nat) (hgam : gam < 49) (hd : gam / 7 ≠ 0) :
    hatA7 2 witnessA2 gam = Cyc7.ofInt (-1) := by
  unfold hatA7
  change c7FinSum (fun x => if witnessA2 x then chi7 2 gam x else Cyc7.zero) (7 * 7) = Cyc7.ofInt (-1)
  rw [c7FinSum_base7_split]
  have hinner : ∀ r, r < 7 →
      c7FinSum (fun q => if witnessA2 (r + 7 * q) then chi7 2 gam (r + 7 * q) else Cyc7.zero) 7 =
      if r = 0 then Cyc7.ofInt (-1) else Cyc7.zero := by
    intro r hr
    have hchi : ∀ q, q < 7 →
        chi7 2 gam (r + 7 * q) = Cyc7.mul (Cyc7.zetaPow ((gam % 7) * r)) (Cyc7.zetaPow ((gam / 7) * q)) := by
      intro q hq
      unfold chi7
      simp only [f7Dot]
      have hm1 : (r + 7 * q) % 7 = r := by omega
      have hd1 : (r + 7 * q) / 7 = q := by omega
      have hq7 : q % 7 = q := Nat.mod_eq_of_lt hq
      have hd7 : (gam / 7) % 7 = gam / 7 := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hd1, hq7, hd7]
      simp only [Nat.add_zero]
      rw [Cyc7.zetaPow_mod, Cyc7.zetaPow_add, Cyc7.zetaPow_mod]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [ite_true]
      have heq : ∀ q, q < 7 →
          (if witnessA2 (0 + 7 * q) then chi7 2 gam (0 + 7 * q) else Cyc7.zero) =
          (if q != 0 then Cyc7.zetaPow ((gam / 7) * q) else Cyc7.zero) := by
        intro q hq
        have hw : witnessA2 (0 + 7 * q) = (q != 0) := by
          unfold witnessA2
          have hm : (0 + 7 * q) % 7 = 0 := by omega
          rw [hm]
          cases q <;> simp
        rw [hw]
        cases hq0 : (q != 0)
        · rfl
        · simp only [ite_true]
          rw [hchi q hq]
          simp only [Nat.mul_zero]
          exact Cyc7.one_mul _
      rw [c7FinSum_congr 7 heq]
      exact chi7_sum_nonzero_1d ⟨gam / 7, by omega⟩ hd
    · simp only [hr0, ite_false]
      by_cases hr6 : r = 6
      · subst hr6
        have hz : ∀ q, q < 7 →
            (if witnessA2 (6 + 7 * q) then chi7 2 gam (6 + 7 * q) else Cyc7.zero) = Cyc7.zero := by
          intro q _
          have hw : witnessA2 (6 + 7 * q) = false := by
            unfold witnessA2
            have hm : (6 + 7 * q) % 7 = 6 := by omega
            rw [hm]; rfl
          rw [hw]; rfl
        rw [c7FinSum_congr 7 hz, c7FinSum_zero]
      · have htr : ∀ q, q < 7 →
            (if witnessA2 (r + 7 * q) then chi7 2 gam (r + 7 * q) else Cyc7.zero) =
            Cyc7.mul (Cyc7.zetaPow ((gam % 7) * r)) (Cyc7.zetaPow ((gam / 7) * q)) := by
          intro q hq
          have hw : witnessA2 (r + 7 * q) = true := by
            unfold witnessA2
            have hm : (r + 7 * q) % 7 = r := by omega
            have hne6 : (r != 6) = true := by simp [hr6]
            have hne0 : (r + 7 * q != 0) = true := by simp [hr0]
            rw [hm, hne6, hne0]; rfl
          rw [hw]; exact hchi q hq
        rw [c7FinSum_congr 7 htr, c7FinSum_mul_left]
        have h1d := chi7_sum_single_1d ⟨gam / 7, by omega⟩
        dsimp only at h1d
        rw [h1d]
        simp [hd, Cyc7.mul_zero]
  rw [c7FinSum_congr 7 hinner, c7FinSum_indicator (fun _ => Cyc7.ofInt (-1)) 0 7 (by omega)]

theorem witnessA2_spec_10_ann_7 (gam : Nat) (hgam : gam < 49)
    (hspec : 10 <= Cyc7.galoisNorm (hatA7 2 witnessA2 gam)) : f7Dot 2 gam 7 = 0 := by
  by_cases hd : gam / 7 = 0
  · simp [f7Dot, hd]
  · exfalso
    have hhat := witnessA2_hat_off_axis gam hgam hd
    rw [hhat, Cyc7.galoisNorm_ofInt] at hspec
    omega

/-- **NON-VACUITY OF `f7_bogolyubov_subspace_inclusion` ON `F_7^2`**:
    For `A = witnessA2` (`|A| = 41`, not a subspace since `0 ∉ A`, and not closed under
    the annihilator subspace `V = {(0, y)}`) and `eta = 10`, the nonzero element
    `x = 7 = (0, 1) ∈ Ann(Spec_10(A))` satisfies all hypotheses of both
    `f7_bogolyubov_r4_lower_bound` and `f7_bogolyubov_subspace_inclusion`, yielding an
    explicit 4-tuple `(a1, a2, a3, a4) ∈ A^4` with `(a1 + a2) - (a3 + a4) = 7`. -/
theorem nonvacuity_f7_bogolyubov :
    witnessA2 0 = false ∧
    witnessA2 7 = true ∧
    setCard7 2 witnessA2 = 41 ∧
    inAnnihilator7 2 witnessA2 10 7 ∧
    (0 : Int) <= 10 ∧
    10 * (7 ^ 2 : Int) < setCard7 2 witnessA2 * setCard7 2 witnessA2 * setCard7 2 witnessA2 ∧
    ∃ a1 a2 a3 a4 : Nat,
      a1 < 7 ^ 2 ∧ a2 < 7 ^ 2 ∧ a3 < 7 ^ 2 ∧ a4 < 7 ^ 2 ∧
      witnessA2 a1 = true ∧ witnessA2 a2 = true ∧ witnessA2 a3 = true ∧ witnessA2 a4 = true ∧
      f7Sub 2 (f7Add 2 a1 a2) (f7Add 2 a3 a4) = 7 := by
  have hcard : setCard7 2 witnessA2 = 41 := witnessA2_card
  have hann : inAnnihilator7 2 witnessA2 10 7 := by
    intro gam hgam hspec
    exact witnessA2_spec_10_ann_7 gam hgam hspec
  have hthresh : 10 * (7 ^ 2 : Int) <
      setCard7 2 witnessA2 * setCard7 2 witnessA2 * setCard7 2 witnessA2 := by
    rw [hcard]; omega
  refine ⟨rfl, rfl, hcard, hann, by omega, hthresh, ?_⟩
  exact f7_bogolyubov_subspace_inclusion 2 7 witnessA2 10 (by omega)
    (by rw [hcard]; omega) hthresh (by omega) hann

end Erdos142.F7Bogolyubov
