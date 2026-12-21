set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M033 — Exact `F_5^n` Bogolyubov Subspace Core over `Z[ζ_5]`

- **Original atlas filename:** `F5_Bogolyubov_SubspaceCore.lean`
- **Namespace:** `Erdos142.F5Bogolyubov`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `REVISED_DEFECT_REFUTED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation on earlier tactic errors (`conj_conj`, `galoisNorm_mul_conj_eq_sq`,
and one-line `;` tactic sequencing) AND ended mid-proof of its final theorem
`f5_bogolyubov_r4_lower_bound` with three unresolved `sorry_fix_eta_sign`
placeholders. Auditing the statement of `f5_bogolyubov_r4_lower_bound` revealed a
genuine mathematical defect: it omitted the non-negativity hypothesis `0 <= eta`
(quantifying universally over `eta : Int`), making the claimed inequality
`(a * a) * (a * a) - eta * (5 ^ n : Int) * a <= (5 ^ n : Int) * r4SumDiff5 n A x`
**FALSE** for every dimension `n : Nat` and every `eta < 0` (witnessed by
`A = fun _ => true`, `x = 0`, where `a = 5^n` and `5^n * r4SumDiff5 = (5^n)^4`,
so the left-hand side exceeds the right-hand side by `-eta * (5^n)^2 > 0`).

In this audited module:
1. All **71 mathematically true theorems** from the raw extract (Parts 1–3 through
   `f5_large_spectrum_bound`) are proved **verbatim without weakening** in
   standalone zero-import Lean 4.36.0 Core.
2. The false universal statement of original `f5_bogolyubov_r4_lower_bound` is
   formally **refuted** both universally (`defect_f5_bogolyubov_r4_lower_bound_refuted`)
   and across every dimension `n : Nat` and every `eta < 0`
   (`defect_f5_bogolyubov_r4_lower_bound_refuted_all_n`).
3. The honestly **corrected** Bogolyubov lower bound is proved under `0 <= eta`
   both in its sharper `5^n - |A|` form (`f5_bogolyubov_r4_lower_bound_sharp`) and
   in its original `5^n` form (`f5_bogolyubov_r4_lower_bound_corrected`), alongside
   the exact non-positive-`eta` bound (`f5_bogolyubov_r4_lower_bound_nonpos_eta`),
   the explicit 4-tuple extraction (`r4SumDiff5_pos_imp_4tuple`), Bogolyubov's
   subspace containment `Ann(Spec_eta(A)) ⊆ 2A - 2A`
   (`f5_bogolyubov_subspace_in_2A_sub_2A`), and a concrete non-subspace,
   non-coset-union non-vacuity witness on `F_5^2` (`nonvacuity_f5_bogolyubov`).

**Exact formal boundary:** This module formalizes the classical Fourier-analytic
Bogolyubov (1939) annihilator-subspace lemma over `F_5^n` using exact `Z[ζ_5]`
arithmetic, together with the Parseval large-spectrum bound
`|Spec_eta(A)| * eta <= 2 * 5^n * |A|` and subspace closure of `Ann(Spec_eta(A))`.
It does not formalize a codimension-to-cardinality lower bound for `Ann(Spec_eta(A))`
or Sanders' quasi-polynomial Bogolyubov-Ruzsa theorem, and does not resolve
Erdős Problem #142.
-/

namespace Erdos142.F5Bogolyubov

/-! ### Part 1: Exact 5th Cyclotomic Ring `Z[ζ_5]` & Root-of-Unity Trace Lower Bound -/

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
def add (u v : Cyc5) : Cyc5 := ⟨u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3⟩
def mul (u v : Cyc5) : Cyc5 :=
  let c0 := u.a0 * v.a0
  let c1 := u.a0 * v.a1 + u.a1 * v.a0
  let c2 := u.a0 * v.a2 + u.a1 * v.a1 + u.a2 * v.a0
  let c3 := u.a0 * v.a3 + u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
  let c4 := u.a1 * v.a3 + u.a2 * v.a2 + u.a3 * v.a1
  let c5 := u.a2 * v.a3 + u.a3 * v.a2
  let c6 := u.a3 * v.a3
  ⟨c0 + c5 - c4, c1 + c6 - c4, c2 - c4, c3 - c4⟩
def conj (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a1, -u.a1, u.a3 - u.a1, u.a2 - u.a1⟩
def galois2 (u : Cyc5) : Cyc5 := ⟨u.a0 - u.a2, u.a3 - u.a2, u.a1 - u.a2, -u.a2⟩
def tr (u : Cyc5) : Int := 4 * u.a0 - u.a1 - u.a2 - u.a3
def galoisNorm (u : Cyc5) : Int := let p := mul u (conj u); 2 * p.a0 - p.a2

theorem add_zero (u : Cyc5) : add u zero = u := by
  cases u; simp [add, zero]

theorem zero_add (u : Cyc5) : add zero u = u := by
  cases u; simp [add, zero]

theorem mul_zero (u : Cyc5) : mul u zero = zero := by
  cases u; simp [mul, zero]

theorem zero_mul (u : Cyc5) : mul zero u = zero := by
  cases u; simp [mul, zero]

theorem mul_one (u : Cyc5) : mul u one = u := by
  cases u; simp [mul, one]

theorem one_mul (u : Cyc5) : mul one u = u := by
  cases u; simp [mul, one]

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

theorem tr_add (u v : Cyc5) : tr (add u v) = tr u + tr v := by
  cases u; cases v; simp [tr, add]; omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc5) : tr (mul u (conj u)) = 2 * galoisNorm u := by
  cases u; unfold tr galoisNorm mul conj; dsimp only; grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem galoisNorm_nonneg (u : Cyc5) : 0 <= galoisNorm u := by
  cases u with
  | mk a0 a1 a2 a3 =>
    unfold galoisNorm mul conj; dsimp only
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
    have hid :
        2 * (2 * (a0 * (a0 - a1) + (a2 * (a2 - a1) + a3 * (a3 - a1)) -
                  (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1)) -
             (a0 * (a3 - a1) + a1 * -a1 + a2 * (a0 - a1) -
              (a1 * (a2 - a1) + a2 * (a3 - a1) + a3 * -a1))) =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) +
        a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 := by grind
    omega

theorem galoisNorm_mul_conj_eq_sq (u : Cyc5) : galoisNorm (mul u (conj u)) = galoisNorm (mul u u) := by
  unfold galoisNorm
  have h1 : mul (mul u (conj u)) (conj (mul u (conj u))) = mul (mul u u) (conj (mul u u)) := by
    rw [conj_mul, conj_mul, conj_conj, mul_assoc, mul_comm (conj u) u, ← mul_assoc (conj u) u (conj u),
        mul_comm (conj u) u, mul_assoc u (conj u) (conj u), ← mul_assoc u u]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc5) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = galoisNorm (mul u (galois2 u)) := by
    cases u; unfold galoisNorm mul conj galois2; dsimp only; grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => one
  | 1 => z1
  | 2 => z2
  | 3 => z3
  | _ => z4

theorem zetaPow_mod (r : Nat) : zetaPow (r % 5) = zetaPow r := by
  unfold zetaPow; simp

theorem zetaPow_add_fin : ∀ r1 r2 : Fin 5, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 5, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 5, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 5, conj (zetaPow r.val) = zetaPow (5 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (4 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 5, Nat.mod_lt r (by omega)⟩
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (4 * r), ← zetaPow_mod (5 - r % 5)]
  have hm : (5 - r % 5) % 5 = (4 * r) % 5 := by omega
  rw [hm]

/-- Exact root-of-unity trace lower bound over `Z[ζ_5]`:
    for every `u : Cyc5` and every `r : Nat`,
    `-2 * galoisNorm u <= tr (mul (mul u (conj u)) (zetaPow r))`. -/
theorem tr_mul_conj_zeta_lb (u : Cyc5) (r : Nat) :
    -2 * galoisNorm u <= tr (mul (mul u (conj u)) (zetaPow r)) := by
  have hnn : 0 <= 2 * galoisNorm (mul u (add one (zetaPow r))) := by
    have hgn := galoisNorm_nonneg (mul u (add one (zetaPow r)))
    omega
  have hr : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  have hid : 2 * galoisNorm (mul u (add one (zetaPow r))) =
             4 * galoisNorm u + 2 * tr (mul (mul u (conj u)) (zetaPow r)) := by
    cases u; unfold zetaPow
    match hr with
    | Or.inl h0 => rw [h0]; unfold galoisNorm tr add mul conj one; dsimp only; grind
    | Or.inr (Or.inl h1) => rw [h1]; unfold galoisNorm tr add mul conj one z1; dsimp only; grind
    | Or.inr (Or.inr (Or.inl h2)) => rw [h2]; unfold galoisNorm tr add mul conj one z2; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => rw [h3]; unfold galoisNorm tr add mul conj one z3; dsimp only; grind
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) => rw [h4]; unfold galoisNorm tr add mul conj one z4; dsimp only; grind
  omega

end Cyc5

/-! ### Part 2: Finite Sums, Base-5 Group `F_5^n` & Exact Harmonic Analysis -/

def indInt (b : Bool) : Int := if b then 1 else 0

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

theorem intFinSum_congr {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_add (f g : Nat → Int) : ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_add f g k]; omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_left c f k]; grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) : ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum]; rw [intFinSum_mul_right c f k]; grind

theorem intFinSum_mono {f g : Nat → Int} : ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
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
    · match @intFinSum_pos_exists f k (by omega) with
      | ⟨i, hi, hpos⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hpos⟩

theorem c5FinSum_congr {f g : Nat → Cyc5} : ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_zero : ∀ k, c5FinSum (fun _ => Cyc5.zero) k = Cyc5.zero
  | 0 => rfl
  | k + 1 => by simp [c5FinSum, c5FinSum_zero k, Cyc5.add_zero]

theorem c5FinSum_add (f g : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.add (f i) (g i)) k = Cyc5.add (c5FinSum f k) (c5FinSum g k)
  | 0 => by simp [c5FinSum, Cyc5.add_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_add f g k]
    cases c5FinSum f k; cases c5FinSum g k; cases f k; cases g k
    simp [Cyc5.add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.mul c (f i)) k = Cyc5.mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, Cyc5.mul_zero]
  | k + 1 => by simp only [c5FinSum]; rw [c5FinSum_mul_left c f k, Cyc5.mul_add]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) : ∀ k, c5FinSum (fun i => Cyc5.mul (f i) c) k = Cyc5.mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, Cyc5.zero_mul]
  | k + 1 => by simp only [c5FinSum]; rw [c5FinSum_mul_right c f k, Cyc5.add_mul]

theorem c5FinSum_conj (f : Nat → Cyc5) : ∀ k, Cyc5.conj (c5FinSum f k) = c5FinSum (fun i => Cyc5.conj (f i)) k
  | 0 => by simp [c5FinSum, Cyc5.conj, Cyc5.zero]
  | k + 1 => by simp only [c5FinSum]; rw [Cyc5.conj_add, c5FinSum_conj f k]

theorem c5FinSum_tr (f : Nat → Cyc5) : ∀ k, Cyc5.tr (c5FinSum f k) = intFinSum (fun i => Cyc5.tr (f i)) k
  | 0 => by simp [c5FinSum, intFinSum, Cyc5.tr, Cyc5.zero]
  | k + 1 => by simp only [c5FinSum, intFinSum, Cyc5.tr_add, c5FinSum_tr f k]

theorem c5FinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, c5FinSum (fun i => c5FinSum (fun j => F i j) k) m = c5FinSum (fun j => c5FinSum (fun i => F i j) m) k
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
    ∀ m, c5FinSum f (5 * m) = c5FinSum (fun r => c5FinSum (fun q => f (r + 5 * q)) m) 5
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
    simp [Cyc5.add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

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
    have hlt := f5Add_lt n (x / 5) (y / 5)
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by simp at hx; simp [f5Add, hx]
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    have hdiv : x / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at hx
      omega
    rw [f5Add_zero_right n (x / 5) hdiv]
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

theorem f5Sub_eq_zero_iff (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) : f5Sub n a b = 0 ↔ a = b := by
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

theorem f5Dot_zero_left : ∀ n x, f5Dot n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by simp [f5Dot, f5Dot_zero_left n (x / 5)]

theorem f5Dot_zero_right (n a : Nat) : f5Dot n a 0 = 0 := by
  rw [f5Dot_comm, f5Dot_zero_left]

theorem f5Dot_add_right : ∀ n a x y, f5Dot n a (f5Add n x y) = (f5Dot n a x + f5Dot n a y) % 5
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f5Add, f5Dot]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    rw [hm, hd, f5Dot_add_right n (a / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (a % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((a % 5 * (x % 5) + f5Dot n (a / 5) (x / 5)) % 5),
        Nat.mod_mod, Nat.mod_mod (a % 5 * (y % 5) + f5Dot n (a / 5) (y / 5)), ← Nat.add_mod]
    congr 1
    grind

theorem f5Dot_neg_right : ∀ n a x, f5Dot n a (f5Neg n x) = (4 * f5Dot n a x) % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Neg, f5Dot]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Dot_neg_right n (a / 5) (x / 5)]
    have h4x : (5 - x % 5) % 5 = (4 * (x % 5)) % 5 := by omega
    rw [h4x, Nat.add_mod, Nat.mul_mod (a % 5), Nat.mod_mod (4 * (x % 5)), ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    grind

theorem chi5_comm (n a x : Nat) : chi5 n a x = chi5 n x a := by
  unfold chi5; rw [f5Dot_comm]

theorem chi5_zero_left (n x : Nat) : chi5 n 0 x = Cyc5.one := by
  unfold chi5; rw [f5Dot_zero_left]; rfl

theorem chi5_add_right (n a x y : Nat) : chi5 n a (f5Add n x y) = Cyc5.mul (chi5 n a x) (chi5 n a y) := by
  unfold chi5; rw [f5Dot_add_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]

theorem chi5_conj (n a x : Nat) : Cyc5.conj (chi5 n a x) = chi5 n a (f5Neg n x) := by
  unfold chi5; rw [f5Dot_neg_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_conj]

theorem chi5_sub_left (n a b x : Nat) : chi5 n (f5Sub n a b) x = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) := by
  rw [chi5_comm, chi5_comm n a x, chi5_comm n b x, f5Sub, chi5_add_right, chi5_conj]

theorem chi5_sub_right (n a x y : Nat) : chi5 n a (f5Sub n x y) = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n a y)) := by
  rw [f5Sub, chi5_add_right, chi5_conj]

theorem chi5_sum_single_1d : ∀ d : Fin 5, c5FinSum (fun r => Cyc5.zetaPow (d.val * r)) 5 = if d.val = 0 then Cyc5.ofInt 5 else Cyc5.zero := by
  decide

theorem chi5_sum_single :
    ∀ n c, c < 5 ^ n → c5FinSum (fun x => chi5 n c x) (5 ^ n) = if c = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero
  | 0, c, hc => by
    have h0 : c = 0 := by simp at hc; omega
    subst h0
    simp [c5FinSum, chi5, f5Dot, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.zero_add, Cyc5.one]
  | n + 1, c, hc => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
    rw [h5, c5FinSum_base5_split]
    have hsplit : ∀ r, r < 5 → c5FinSum (fun q => chi5 (n + 1) c (r + 5 * q)) (5 ^ n) =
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
    have hcd_lt : c / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at hc
      omega
    rw [c5FinSum_congr 5 hsplit, c5FinSum_mul_right, chi5_sum_single n (c / 5) hcd_lt]
    have h1d := chi5_sum_single_1d ⟨c % 5, Nat.mod_lt c (by omega)⟩
    dsimp only at h1d
    rw [h1d]
    by_cases hcm : c % 5 = 0
    · by_cases hcd : c / 5 = 0
      · have hc0 : c = 0 := by omega
        subst hc0
        simp only [Nat.zero_mod, Nat.zero_div, ite_true, Cyc5.ofInt, Cyc5.mul]
        have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by rw [Int.pow_succ]; grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc5.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc5.zero_mul]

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

def setCard5 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (5 ^ n)

def hatA5 (n : Nat) (A : Nat → Bool) (gam : Nat) : Cyc5 :=
  c5FinSum (fun x => if A x then chi5 n gam x else Cyc5.zero) (5 ^ n)

theorem hatA5_zero (n : Nat) (A : Nat → Bool) : hatA5 n A 0 = Cyc5.ofInt (setCard5 n A) := by
  unfold hatA5 setCard5
  have haux : ∀ k, c5FinSum (fun x => if A x then chi5 n 0 x else Cyc5.zero) k =
      Cyc5.ofInt (intFinSum (fun x => indInt (A x)) k) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ihr =>
      simp only [c5FinSum, intFinSum]
      rw [ihr, chi5_zero_left]
      cases A r <;> simp [indInt, Cyc5.ofInt, Cyc5.add, Cyc5.one, Cyc5.zero]
  exact haux (5 ^ n)

theorem f5_parseval_set (n : Nat) (A : Nat → Bool) :
    intFinSum (fun gam => Cyc5.galoisNorm (hatA5 n A gam)) (5 ^ n) = 2 * (5 ^ n : Int) * setCard5 n A := by
  let M := 5 ^ n
  have hpl : c5FinSum (fun gam => Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))) M =
             Cyc5.ofInt ((5 ^ n : Int) * setCard5 n A) := by
    have hexp : ∀ gam, gam < M →
        Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam)) =
        c5FinSum (fun x => c5FinSum (fun y => if A x && A y then chi5 n gam (f5Sub n x y) else Cyc5.zero) M) M := by
      intro gam _
      unfold hatA5
      rw [c5FinSum_conj, ← c5FinSum_mul_right]
      apply c5FinSum_congr M
      intro x _
      rw [← c5FinSum_mul_left]
      apply c5FinSum_congr M
      intro y _
      have hcz : Cyc5.conj Cyc5.zero = Cyc5.zero := rfl
      cases A x <;> cases A y <;> simp [hcz, Cyc5.mul_zero, Cyc5.zero_mul, chi5_sub_right]
    rw [c5FinSum_congr M hexp, c5FinSum_swap]
    have hsw : ∀ x, x < M →
        c5FinSum (fun gam => c5FinSum (fun y => if A x && A y then chi5 n gam (f5Sub n x y) else Cyc5.zero) M) M =
        c5FinSum (fun y => c5FinSum (fun gam => if A x && A y then chi5 n gam (f5Sub n x y) else Cyc5.zero) M) M :=
      fun x _ => c5FinSum_swap _ M M
    rw [c5FinSum_congr M hsw]
    have hdiag : ∀ x, x < M →
        c5FinSum (fun y => c5FinSum (fun gam => if A x && A y then chi5 n gam (f5Sub n x y) else Cyc5.zero) M) M =
        if A x then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
      intro x hx
      have hy_e : ∀ y, y < M →
          c5FinSum (fun gam => if A x && A y then chi5 n gam (f5Sub n x y) else Cyc5.zero) M =
          if y = x then (if A x then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero) else Cyc5.zero := by
        intro y hy
        cases hAx : A x
        · simp [c5FinSum_zero]
        · cases hAy : A y
          · by_cases heq : y = x
            · subst heq; rw [hAx] at hAy; contradiction
            · simp [heq, c5FinSum_zero]
          · simp only [Bool.and_self, ite_true]
            have hc : ∀ gam, gam < M → chi5 n gam (f5Sub n x y) = chi5 n (f5Sub n x y) gam :=
              fun gam _ => chi5_comm n gam _
            rw [c5FinSum_congr M hc, chi5_sum_single n (f5Sub n x y) (f5Add_lt n _ _)]
            by_cases heq : y = x
            · have hz0 := (f5Sub_eq_zero_iff n x y hx hy).mpr heq.symm
              rw [hz0]
              simp [heq]
            · have hnz : f5Sub n x y ≠ 0 := fun h0 => heq ((f5Sub_eq_zero_iff n x y hx hy).mp h0).symm
              simp [heq, hnz]
      rw [c5FinSum_congr M hy_e,
          c5FinSum_indicator (fun _ => if A x then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero) x M hx]
    rw [c5FinSum_congr M hdiag]
    unfold setCard5
    have hfin : ∀ k, c5FinSum (fun x => if A x then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero) k =
                     Cyc5.ofInt ((5 ^ n : Int) * intFinSum (fun x => indInt (A x)) k) := by
      intro k
      induction k with
      | zero => simp [c5FinSum, intFinSum, Cyc5.ofInt, Cyc5.zero]
      | succ r ihr =>
        simp only [c5FinSum, intFinSum, ihr]
        cases A r <;> simp [indInt, Cyc5.ofInt, Cyc5.add, Cyc5.zero] <;> grind
    exact hfin M
  have htr := congrArg Cyc5.tr hpl
  rw [c5FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc5.tr (Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam)))) M =
            2 * intFinSum (fun gam => Cyc5.galoisNorm (hatA5 n A gam)) M := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro gam _
    exact Cyc5.tr_mul_conj_eq_2gnorm _
  rw [hl] at htr
  simp [Cyc5.ofInt, Cyc5.tr] at htr
  dsimp only [M] at htr
  have h2r : 4 * ((5 ^ n : Int) * setCard5 n A) = 2 * (2 * (5 ^ n : Int) * setCard5 n A) := by grind
  rw [h2r] at htr
  omega

/-! ### Part 3: Exact 4-Fold Sum-Difference Representation Count & Bogolyubov Subspace Theorem -/

/-- Exact count of `(a1, a2, a3, a4) ∈ A^4` with `(a1 + a2) - (a3 + a4) = x` in `F_5^n`. -/
def r4SumDiff5 (n : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun a3 => intFinSum (fun a4 =>
    if A a1 && A a2 && A a3 && A a4 && decide (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x) then 1 else 0)
    (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)

/-- Exact `Z[ζ_5]` 4-fold sum-difference Fourier identity: for every `x < 5^n`,
    `4 * (5^n : Int) * r4SumDiff5 n A x = ∑_{γ < 5^n} tr ((|hatA5(γ)|^2)^2 * conj(chi5 n γ x))`. -/
theorem f5_r4SumDiff_fourier (n x : Nat) (A : Nat → Bool) (hx : x < 5 ^ n) :
    4 * (5 ^ n : Int) * r4SumDiff5 n A x =
      intFinSum (fun gam =>
        let w := Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))
        Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) := by
  let M := 5 ^ n
  let term : Nat → Nat → Nat → Nat → Nat → Cyc5 := fun gam a1 a2 a3 a4 =>
    if A a1 && A a2 && A a3 && A a4 then
      chi5 n gam (f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x)
    else Cyc5.zero
  have hc5_eq :
      c5FinSum (fun gam =>
        let w := Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))
        Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam x))) M =
      Cyc5.ofInt ((5 ^ n : Int) * r4SumDiff5 n A x) := by
    have hexp : ∀ gam, gam < M →
        Cyc5.mul (Cyc5.mul (Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam)))
                           (Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))))
                 (Cyc5.conj (chi5 n gam x)) =
        c5FinSum (fun a1 => c5FinSum (fun a2 => c5FinSum (fun a3 => c5FinSum (fun a4 =>
          term gam a1 a2 a3 a4) M) M) M) M := by
      intro gam _
      let g : Nat → Cyc5 := fun a => if A a then chi5 n gam a else Cyc5.zero
      have h4m : ∀ x1 y1 x2 y2 : Cyc5,
          Cyc5.mul (Cyc5.mul x1 y1) (Cyc5.mul x2 y2) = Cyc5.mul (Cyc5.mul x1 x2) (Cyc5.mul y1 y2) := by
        intro x1 y1 x2 y2
        rw [Cyc5.mul_assoc, ← Cyc5.mul_assoc y1 x2 y2, Cyc5.mul_comm y1 x2,
            Cyc5.mul_assoc x2 y1 y2, ← Cyc5.mul_assoc]
      change Cyc5.mul (Cyc5.mul (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M)))
                                (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M)))) (Cyc5.conj (chi5 n gam x)) = _
      rw [h4m (c5FinSum g M) _ (c5FinSum g M) _, c5FinSum_conj,
          ← c5FinSum_mul_right, ← c5FinSum_mul_right, ← c5FinSum_mul_right]
      have h1 : ∀ a1, a1 < M →
          Cyc5.mul (Cyc5.mul (Cyc5.mul (g a1) (c5FinSum g M))
                             (Cyc5.mul (c5FinSum (fun a => Cyc5.conj (g a)) M)
                                       (c5FinSum (fun a => Cyc5.conj (g a)) M)))
                   (Cyc5.conj (chi5 n gam x)) =
          c5FinSum (fun a2 => c5FinSum (fun a3 => c5FinSum (fun a4 => term gam a1 a2 a3 a4) M) M) M := by
        intro a1 _
        rw [← c5FinSum_mul_left, ← c5FinSum_mul_right, ← c5FinSum_mul_right]
        apply c5FinSum_congr M; intro a2 _
        rw [← c5FinSum_mul_right, ← c5FinSum_mul_left, ← c5FinSum_mul_right]
        apply c5FinSum_congr M; intro a3 _
        rw [← c5FinSum_mul_left, ← c5FinSum_mul_left, ← c5FinSum_mul_right]
        apply c5FinSum_congr M; intro a4 _
        unfold g term
        have hcz : Cyc5.conj Cyc5.zero = Cyc5.zero := rfl
        cases A a1 <;> cases A a2 <;> cases A a3 <;> cases A a4 <;>
          simp [hcz, Cyc5.mul_zero, Cyc5.zero_mul]
        rw [chi5_sub_right, chi5_sub_right, chi5_add_right, chi5_add_right, Cyc5.conj_mul]
      exact c5FinSum_congr M h1
    rw [c5FinSum_congr M hexp, c5FinSum_swap]
    have hsw : ∀ a1, a1 < M →
        c5FinSum (fun gam => c5FinSum (fun a2 => c5FinSum (fun a3 => c5FinSum (fun a4 => term gam a1 a2 a3 a4) M) M) M) M =
        c5FinSum (fun a2 => c5FinSum (fun a3 => c5FinSum (fun a4 => c5FinSum (fun gam => term gam a1 a2 a3 a4) M) M) M) M := by
      intro a1 _
      rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro a2 _
      rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro a3 _
      rw [c5FinSum_swap]
    rw [c5FinSum_congr M hsw]
    have hinner : ∀ a1 a2 a3 a4, a1 < M → a2 < M → a3 < M → a4 < M →
        c5FinSum (fun gam => term gam a1 a2 a3 a4) M =
        Cyc5.ofInt ((5 ^ n : Int) * (if A a1 && A a2 && A a3 && A a4 && decide (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x) then 1 else 0)) := by
      intro a1 a2 a3 a4 _ _ _ _
      cases hA : (A a1 && A a2 && A a3 && A a4)
      · unfold term
        simp only [hA, Bool.false_eq_true, ite_false, Bool.false_and]
        rw [c5FinSum_zero]
        rfl
      · unfold term; simp only [hA, ite_true, Bool.true_and]
        have hc : ∀ gam, gam < M → chi5 n gam (f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x) =
                  chi5 n (f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x) gam :=
          fun gam _ => chi5_comm n gam _
        dsimp only [M]
        have hsub_lt : f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x < 5 ^ n := f5Add_lt n _ _
        rw [c5FinSum_congr (5 ^ n) hc, chi5_sum_single n _ hsub_lt]
        by_cases heq : f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x
        · have hz0 : f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x = 0 :=
            (f5Sub_eq_zero_iff n _ x (f5Add_lt n _ _) hx).mpr heq
          rw [hz0]
          simp [heq]
        · have hnz : f5Sub n (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4)) x ≠ 0 :=
            fun h0 => heq ((f5Sub_eq_zero_iff n _ x (f5Add_lt n _ _) hx).mp h0)
          simp [heq, hnz, Cyc5.ofInt, Cyc5.zero]
    have hpull : ∀ (F : Nat → Int) k, c5FinSum (fun i => Cyc5.ofInt (F i)) k = Cyc5.ofInt (intFinSum F k) := by
      intro F k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c5FinSum, intFinSum]
        rw [ihr]
        simp [Cyc5.ofInt, Cyc5.add]
    have h4e : c5FinSum (fun a1 => c5FinSum (fun a2 => c5FinSum (fun a3 => c5FinSum (fun a4 =>
                 c5FinSum (fun gam => term gam a1 a2 a3 a4) M) M) M) M) M =
               Cyc5.ofInt (intFinSum (fun a1 => intFinSum (fun a2 => intFinSum (fun a3 => intFinSum (fun a4 =>
                 (5 ^ n : Int) * (if A a1 && A a2 && A a3 && A a4 && decide (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x) then 1 else 0)) M) M) M) M) := by
      rw [← hpull]; apply c5FinSum_congr M; intro a1 h1
      rw [← hpull]; apply c5FinSum_congr M; intro a2 h2
      rw [← hpull]; apply c5FinSum_congr M; intro a3 h3
      rw [← hpull]; apply c5FinSum_congr M; intro a4 h4
      exact hinner a1 a2 a3 a4 h1 h2 h3 h4
    rw [h4e]; congr 1; unfold r4SumDiff5
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a1 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a2 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro a3 _
    rw [← intFinSum_mul_left]
  have htr := congrArg Cyc5.tr hc5_eq
  rw [c5FinSum_tr] at htr
  have htr_rhs : Cyc5.tr (Cyc5.ofInt ((5 ^ n : Int) * r4SumDiff5 n A x)) = 4 * (5 ^ n : Int) * r4SumDiff5 n A x := by
    simp [Cyc5.ofInt, Cyc5.tr]; grind
  rw [htr_rhs] at htr
  dsimp only [M] at htr
  exact htr.symm

/-- Large-spectrum membership, cardinality, and annihilator subspace `Ann(Spec_η(A))`. -/
def inLargeSpec5 (n : Nat) (A : Nat → Bool) (eta : Int) (gam : Nat) : Prop :=
  eta <= Cyc5.galoisNorm (hatA5 n A gam)

def specCard5 (n : Nat) (A : Nat → Bool) (eta : Int) : Int :=
  intFinSum (fun gam => if eta <= Cyc5.galoisNorm (hatA5 n A gam) then 1 else 0) (5 ^ n)

/-- Annihilator subspace `V = {x : ∀ γ < 5^n, γ ∈ Spec_η(A) → ⟨γ, x⟩ = 0 mod 5}`. -/
def inAnnihilator5 (n : Nat) (A : Nat → Bool) (eta : Int) (x : Nat) : Prop :=
  ∀ gam, gam < 5 ^ n → inLargeSpec5 n A eta gam → f5Dot n gam x = 0

theorem inAnnihilator5_zero (n : Nat) (A : Nat → Bool) (eta : Int) :
    inAnnihilator5 n A eta 0 :=
  fun gam _ _ => f5Dot_zero_right n gam

theorem inAnnihilator5_add (n : Nat) (A : Nat → Bool) (eta : Int) (x y : Nat)
    (hx : inAnnihilator5 n A eta x) (hy : inAnnihilator5 n A eta y) :
    inAnnihilator5 n A eta (f5Add n x y) := by
  intro gam hgam hspec
  rw [f5Dot_add_right, hx gam hgam hspec, hy gam hgam hspec]

theorem inAnnihilator5_neg (n : Nat) (A : Nat → Bool) (eta : Int) (x : Nat)
    (hx : inAnnihilator5 n A eta x) :
    inAnnihilator5 n A eta (f5Neg n x) := by
  intro gam hgam hspec
  rw [f5Dot_neg_right, hx gam hgam hspec]

/-- Exact Large-Spectrum Cardinality Bound (`|Spec_η(A)| * η <= 2 * 5^n * |A|`). -/
theorem f5_large_spectrum_bound (n : Nat) (A : Nat → Bool) (eta : Int) :
    specCard5 n A eta * eta <= 2 * (5 ^ n : Int) * setCard5 n A := by
  rw [← f5_parseval_set n A]
  unfold specCard5
  rw [← intFinSum_mul_right eta]
  apply intFinSum_mono (5 ^ n)
  intro gam _
  by_cases h : eta <= Cyc5.galoisNorm (hatA5 n A gam)
  · simp [h]
  · simp [h]; exact Cyc5.galoisNorm_nonneg _

/-! ### Part 4: Formal Defect Refutation, Corrected Bogolyubov Bounds, Subspace Containment & Non-Vacuity -/

/-- **DEFECT REFUTATION (ALL DIMENSIONS `n : Nat`, ALL `eta < 0`)**:
    The original draft stated `f5_bogolyubov_r4_lower_bound` without `0 <= eta`.
    For EVERY `n : Nat` and EVERY `eta < 0`, taking `A = fun _ => true` (so `a = 5^n`)
    and `x = 0` satisfies `x < 5^n` and `inAnnihilator5 n A eta 0`, yet
    `(5^n : Int) * r4SumDiff5 n A 0 = (5^n)^4 < (5^n)^4 - eta * (5^n)^2`,
    strictly violating the unguarded inequality. -/
theorem defect_f5_bogolyubov_r4_lower_bound_refuted_all_n (n : Nat) (eta : Int) (heta : eta < 0) :
    let A : Nat → Bool := fun _ => true
    let a := setCard5 n A
    0 < 5 ^ n ∧ inAnnihilator5 n A eta 0 ∧
      (5 ^ n : Int) * r4SumDiff5 n A 0 < (a * a) * (a * a) - eta * (5 ^ n : Int) * a := by
  dsimp only
  have h5pos : 0 < 5 ^ n := Nat.pow_pos (by omega)
  refine ⟨h5pos, inAnnihilator5_zero n (fun _ => true) eta, ?_⟩
  have hones : ∀ k : Nat, intFinSum (fun _ => (1 : Int)) k = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ihr => simp only [intFinSum, ihr]; omega
  have ha : setCard5 n (fun _ => true) = (5 ^ n : Int) := by
    unfold setCard5 indInt
    simp only [ite_true]
    rw [hones (5 ^ n)]
    simp
  have hfour := f5_r4SumDiff_fourier n 0 (fun _ => true) h5pos
  have hhat : ∀ gam, gam < 5 ^ n →
      hatA5 n (fun _ => true) gam = if gam = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
    intro gam hgam
    unfold hatA5
    simp only [ite_true]
    exact chi5_sum_single n gam hgam
  have hterm : ∀ gam, gam < 5 ^ n →
      (let w := Cyc5.mul (hatA5 n (fun _ => true) gam) (Cyc5.conj (hatA5 n (fun _ => true) gam))
       Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam 0)))) =
      (if gam = 0 then 4 * (((5 ^ n : Int) * (5 ^ n : Int)) * ((5 ^ n : Int) * (5 ^ n : Int))) else 0) := by
    intro gam hgam
    dsimp only
    rw [hhat gam hgam]
    by_cases h0 : gam = 0
    · subst h0
      rw [chi5_zero_left]
      simp [Cyc5.ofInt, Cyc5.conj, Cyc5.mul, Cyc5.tr, Cyc5.one]
    · simp only [h0, ite_false]
      rw [Cyc5.zero_mul, Cyc5.zero_mul, Cyc5.zero_mul]
      rfl
  rw [intFinSum_congr (5 ^ n) hterm,
      intFinSum_indicator (fun _ => 4 * (((5 ^ n : Int) * (5 ^ n : Int)) * ((5 ^ n : Int) * (5 ^ n : Int)))) 0 (5 ^ n) h5pos] at hfour
  have h4r : 4 * (5 ^ n : Int) * r4SumDiff5 n (fun _ => true) 0 =
             4 * ((5 ^ n : Int) * r4SumDiff5 n (fun _ => true) 0) := by grind
  rw [h4r] at hfour
  have hMpos : (0 : Int) < (5 ^ n : Int) := by
    have : 0 < ((5 ^ n : Nat) : Int) := Int.natCast_pos.mpr h5pos
    simpa using this
  have hMsq_pos : (0 : Int) < (5 ^ n : Int) * (5 ^ n : Int) := Int.mul_pos hMpos hMpos
  have hneg : eta * ((5 ^ n : Int) * (5 ^ n : Int)) < 0 := Int.mul_neg_of_neg_of_pos heta hMsq_pos
  rw [ha]
  have hre : eta * (5 ^ n : Int) * (5 ^ n : Int) = eta * ((5 ^ n : Int) * (5 ^ n : Int)) := by grind
  omega

/-- **FORMAL REFUTATION OF ORIGINAL `f5_bogolyubov_r4_lower_bound`**:
    The universally quantified statement over `eta : Int` from the raw draft is false. -/
theorem defect_f5_bogolyubov_r4_lower_bound_refuted :
    ¬ (∀ (n x : Nat) (A : Nat → Bool) (eta : Int),
        x < 5 ^ n → inAnnihilator5 n A eta x →
        let a := setCard5 n A
        (a * a) * (a * a) - eta * (5 ^ n : Int) * a <= (5 ^ n : Int) * r4SumDiff5 n A x) := by
  intro hAll
  have hce := defect_f5_bogolyubov_r4_lower_bound_refuted_all_n 0 (-1) (by omega)
  have hbad := hAll 0 0 (fun _ => true) (-1) hce.1 hce.2.1
  have hlt := hce.2.2
  dsimp only at hbad hlt
  omega

/-- **REPAIRED SHARP BOGOLYUBOV LOWER BOUND ON `F_5^n` (UNDER `0 <= eta`)**:
    Excluding the `γ = 0` mode from the Parseval error sum yields the sharper factor
    `((5^n : Int) - a)` (exact equality on `A = F_5^n`):
      `(a^4) - eta * (5^n - a) * a <= 5^n * r4SumDiff5 n A x`. -/
theorem f5_bogolyubov_r4_lower_bound_sharp (n x : Nat) (A : Nat → Bool) (eta : Int)
    (hx : x < 5 ^ n) (hV : inAnnihilator5 n A eta x) (heta : 0 <= eta) :
    let a := setCard5 n A
    (a * a) * (a * a) - eta * ((5 ^ n : Int) - a) * a <= (5 ^ n : Int) * r4SumDiff5 n A x := by
  dsimp only
  let a := setCard5 n A
  have hfour := f5_r4SumDiff_fourier n x A hx
  have hhat0 : hatA5 n A 0 = Cyc5.ofInt a := hatA5_zero n A
  have hgn0 : Cyc5.galoisNorm (hatA5 n A 0) = 2 * (a * a) := by
    rw [hhat0]; simp [Cyc5.ofInt, Cyc5.galoisNorm, Cyc5.mul, Cyc5.conj]
  have hpt : ∀ gam, gam < 5 ^ n →
      (if gam = 0 then 4 * ((a * a) * (a * a)) + 2 * eta * Cyc5.galoisNorm (hatA5 n A 0) else 0) +
      (-(2 * eta)) * Cyc5.galoisNorm (hatA5 n A gam) <=
      let w := Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))
      Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam x))) := by
    intro gam hgam
    dsimp only
    let h := hatA5 n A gam
    let w := Cyc5.mul h (Cyc5.conj h)
    have hw_conj : Cyc5.conj w = w := by
      unfold w; rw [Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_comm]
    have hgn_nn : 0 <= Cyc5.galoisNorm h := Cyc5.galoisNorm_nonneg h
    by_cases h0 : gam = 0
    · subst h0
      have hterm0 : Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n 0 x))) = 4 * ((a * a) * (a * a)) := by
        unfold w h; rw [hhat0, chi5_zero_left]
        simp [Cyc5.ofInt, Cyc5.conj, Cyc5.mul, Cyc5.tr, Cyc5.one]
      rw [hterm0]
      simp only [ite_true]
      have hcancel : (-(2 * eta)) * Cyc5.galoisNorm (hatA5 n A 0) = -(2 * eta * Cyc5.galoisNorm (hatA5 n A 0)) := by
        grind
      omega
    · simp only [h0, ite_false, Int.zero_add]
      by_cases hspec : inLargeSpec5 n A eta gam
      · have hdot0 : f5Dot n gam x = 0 := hV gam hgam hspec
        have hchi1 : chi5 n gam x = Cyc5.one := by
          unfold chi5; rw [hdot0]; rfl
        have hconj1 : Cyc5.conj (chi5 n gam x) = Cyc5.one := by
          rw [hchi1]; rfl
        have htr_nn : 0 <= Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam x))) := by
          rw [hconj1, Cyc5.mul_one]
          have hww : Cyc5.mul w w = Cyc5.mul w (Cyc5.conj w) := by rw [hw_conj]
          rw [hww, Cyc5.tr_mul_conj_eq_2gnorm]
          have hgnw := Cyc5.galoisNorm_nonneg w
          omega
        have hprod_nn : 0 <= eta * Cyc5.galoisNorm h := Int.mul_nonneg heta hgn_nn
        have hre : (-(2 * eta)) * Cyc5.galoisNorm h = -2 * (eta * Cyc5.galoisNorm h) := by grind
        dsimp only [w, h] at htr_nn hprod_nn hre
        omega
      · have hlt : Cyc5.galoisNorm h < eta := by
          unfold inLargeSpec5 at hspec
          change ¬ (eta <= Cyc5.galoisNorm h) at hspec
          omega
        have hle : Cyc5.galoisNorm h <= eta := by omega
        have hww : Cyc5.mul w w = Cyc5.mul w (Cyc5.conj w) := by rw [hw_conj]
        have hchi_c : Cyc5.conj (chi5 n gam x) = Cyc5.zetaPow (f5Dot n gam (f5Neg n x)) := by
          rw [chi5_conj]; rfl
        have hlb := Cyc5.tr_mul_conj_zeta_lb w (f5Dot n gam (f5Neg n x))
        rw [← hww, ← hchi_c] at hlb
        have hgn_w : Cyc5.galoisNorm w <= Cyc5.galoisNorm h * Cyc5.galoisNorm h := by
          unfold w
          rw [Cyc5.galoisNorm_mul_conj_eq_sq]
          exact Cyc5.galoisNorm_mul_self_le h
        have hmul_le : Cyc5.galoisNorm h * Cyc5.galoisNorm h <= eta * Cyc5.galoisNorm h :=
          Int.mul_le_mul_of_nonneg_right hle hgn_nn
        have hre : (-(2 * eta)) * Cyc5.galoisNorm h = -2 * (eta * Cyc5.galoisNorm h) := by grind
        dsimp only [w, h] at hlb hgn_w hmul_le hre
        omega
  have hsum := intFinSum_mono (5 ^ n) hpt
  rw [intFinSum_add,
      intFinSum_indicator (fun _ => 4 * ((a * a) * (a * a)) + 2 * eta * Cyc5.galoisNorm (hatA5 n A 0)) 0 (5 ^ n) (Nat.pow_pos (by omega)),
      intFinSum_mul_left, f5_parseval_set n A, hgn0, ← hfour] at hsum
  have hid :
      4 * ((a * a) * (a * a)) + 2 * eta * (2 * (a * a)) + (-(2 * eta)) * (2 * (5 ^ n : Int) * a) =
      4 * ((a * a) * (a * a) - eta * ((5 ^ n : Int) - a) * a) := by grind
  have h4r : 4 * (5 ^ n : Int) * r4SumDiff5 n A x = 4 * ((5 ^ n : Int) * r4SumDiff5 n A x) := by grind
  rw [hid, h4r] at hsum
  dsimp only [a] at hsum
  omega

/-- **REPAIRED ORIGINAL BOGOLYUBOV LOWER BOUND ON `F_5^n` (UNDER `0 <= eta`)**:
    Adds the exact missing non-negativity hypothesis `heta : 0 <= eta` to the
    original draft's statement and proves it unconditionally from the sharp bound. -/
theorem f5_bogolyubov_r4_lower_bound_corrected (n x : Nat) (A : Nat → Bool) (eta : Int)
    (hx : x < 5 ^ n) (hV : inAnnihilator5 n A eta x) (heta : 0 <= eta) :
    let a := setCard5 n A
    (a * a) * (a * a) - eta * (5 ^ n : Int) * a <= (5 ^ n : Int) * r4SumDiff5 n A x := by
  dsimp only
  let a := setCard5 n A
  have hsharp := f5_bogolyubov_r4_lower_bound_sharp n x A eta hx hV heta
  dsimp only at hsharp
  have hnn : 0 <= eta * (a * a) := Int.mul_nonneg heta (Cyc5.int_sq_nonneg a)
  have hid : (a * a) * (a * a) - eta * ((5 ^ n : Int) - a) * a =
             (a * a) * (a * a) - eta * (5 ^ n : Int) * a + eta * (a * a) := by grind
  dsimp only [a] at hnn hid
  rw [hid] at hsharp
  omega

/-- **NON-POSITIVE `eta` REGIME**:
    When `eta <= 0`, every frequency lies in `Spec_η(A)`, so `x ∈ Ann(Spec_η(A))`
    makes every Fourier mode non-negative and yields `(a^4) <= 5^n * r4SumDiff5 n A x`
    (with no negative-`eta` boost). -/
theorem f5_bogolyubov_r4_lower_bound_nonpos_eta (n x : Nat) (A : Nat → Bool) (eta : Int)
    (hx : x < 5 ^ n) (hV : inAnnihilator5 n A eta x) (heta : eta <= 0) :
    let a := setCard5 n A
    (a * a) * (a * a) <= (5 ^ n : Int) * r4SumDiff5 n A x := by
  dsimp only
  let a := setCard5 n A
  have hfour := f5_r4SumDiff_fourier n x A hx
  have hpt : ∀ gam, gam < 5 ^ n →
      (if gam = 0 then 4 * ((a * a) * (a * a)) else 0) <=
      let w := Cyc5.mul (hatA5 n A gam) (Cyc5.conj (hatA5 n A gam))
      Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n gam x))) := by
    intro gam hgam
    dsimp only
    let h := hatA5 n A gam
    let w := Cyc5.mul h (Cyc5.conj h)
    have hw_conj : Cyc5.conj w = w := by
      unfold w; rw [Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_comm]
    by_cases h0 : gam = 0
    · subst h0
      have hterm0 : Cyc5.tr (Cyc5.mul (Cyc5.mul w w) (Cyc5.conj (chi5 n 0 x))) = 4 * ((a * a) * (a * a)) := by
        unfold w h; rw [hatA5_zero n A, chi5_zero_left]
        simp [Cyc5.ofInt, Cyc5.conj, Cyc5.mul, Cyc5.tr, Cyc5.one]
        rfl
      dsimp only [w, h] at hterm0
      rw [hterm0]
      simp
    · simp only [h0, ite_false]
      have hspec : inLargeSpec5 n A eta gam := by
        unfold inLargeSpec5
        have hnn := Cyc5.galoisNorm_nonneg (hatA5 n A gam)
        omega
      have hdot0 : f5Dot n gam x = 0 := hV gam hgam hspec
      have hconj1 : Cyc5.conj (chi5 n gam x) = Cyc5.one := by
        unfold chi5; rw [hdot0]; rfl
      rw [hconj1, Cyc5.mul_one]
      have hww : Cyc5.mul w w = Cyc5.mul w (Cyc5.conj w) := by rw [hw_conj]
      rw [hww, Cyc5.tr_mul_conj_eq_2gnorm]
      have hgnw := Cyc5.galoisNorm_nonneg w
      omega
  have hsum := intFinSum_mono (5 ^ n) hpt
  rw [intFinSum_indicator (fun _ => 4 * ((a * a) * (a * a))) 0 (5 ^ n) (Nat.pow_pos (by omega)), ← hfour] at hsum
  have h4r : 4 * (5 ^ n : Int) * r4SumDiff5 n A x = 4 * ((5 ^ n : Int) * r4SumDiff5 n A x) := by grind
  rw [h4r] at hsum
  dsimp only [a] at hsum
  omega

/-- Strict positivity of `r4SumDiff5 n A x` extracts an explicit witness tuple
    `(a1, a2, a3, a4) ∈ A^4` with `(a1 + a2) - (a3 + a4) = x` in `F_5^n`. -/
theorem r4SumDiff5_pos_imp_4tuple (n x : Nat) (A : Nat → Bool) (hpos : 0 < r4SumDiff5 n A x) :
    ∃ a1 a2 a3 a4 : Nat,
      a1 < 5 ^ n ∧ a2 < 5 ^ n ∧ a3 < 5 ^ n ∧ a4 < 5 ^ n ∧
      A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
      f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x := by
  unfold r4SumDiff5 at hpos
  obtain ⟨a1, ha1, h1⟩ := intFinSum_pos_exists (5 ^ n) hpos
  obtain ⟨a2, ha2, h2⟩ := intFinSum_pos_exists (5 ^ n) h1
  obtain ⟨a3, ha3, h3⟩ := intFinSum_pos_exists (5 ^ n) h2
  obtain ⟨a4, ha4, h4⟩ := intFinSum_pos_exists (5 ^ n) h3
  have hcond : (A a1 && A a2 && A a3 && A a4 && decide (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x)) = true := by
    cases hc : (A a1 && A a2 && A a3 && A a4 && decide (f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x))
    · simp [hc] at h4
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨a1, a2, a3, a4, ha1, ha2, ha3, ha4, hcond.1.1.1.1, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩

/-- **BOGOLYUBOV SUBSPACE CONTAINMENT ON `F_5^n` (`Ann(Spec_η(A)) ⊆ 2A - 2A`)**:
    Whenever `0 <= eta`, `0 < |A|`, and `eta * (5^n - |A|) < |A|^3`, every element
    `x < 5^n` in the annihilator subspace `Ann(Spec_η(A))` has an explicit
    representation `x = (a1 + a2) - (a3 + a4)` with `a1, a2, a3, a4 ∈ A`. -/
theorem f5_bogolyubov_subspace_in_2A_sub_2A (n x : Nat) (A : Nat → Bool) (eta : Int)
    (hx : x < 5 ^ n) (hV : inAnnihilator5 n A eta x) (heta : 0 <= eta)
    (hApos : 0 < setCard5 n A)
    (hthresh : eta * ((5 ^ n : Int) - setCard5 n A) < setCard5 n A * setCard5 n A * setCard5 n A) :
    ∃ a1 a2 a3 a4 : Nat,
      a1 < 5 ^ n ∧ a2 < 5 ^ n ∧ a3 < 5 ^ n ∧ a4 < 5 ^ n ∧
      A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
      f5Sub n (f5Add n a1 a2) (f5Add n a3 a4) = x := by
  let a := setCard5 n A
  have hlb := f5_bogolyubov_r4_lower_bound_sharp n x A eta hx hV heta
  dsimp only at hlb
  have hdiff_pos : 0 < a * a * a - eta * ((5 ^ n : Int) - a) := by
    change 0 < setCard5 n A * setCard5 n A * setCard5 n A - eta * ((5 ^ n : Int) - setCard5 n A)
    omega
  have hmul_pos : 0 < (a * a * a - eta * ((5 ^ n : Int) - a)) * a :=
    Int.mul_pos hdiff_pos hApos
  have hid : (a * a * a - eta * ((5 ^ n : Int) - a)) * a =
             (a * a) * (a * a) - eta * ((5 ^ n : Int) - a) * a := by grind
  rw [hid] at hmul_pos
  have hMr_pos : 0 < (5 ^ n : Int) * r4SumDiff5 n A x := by
    change (a * a) * (a * a) - eta * ((5 ^ n : Int) - a) * a <= _ at hlb
    omega
  have hr_pos : 0 < r4SumDiff5 n A x := by
    by_cases hr : 0 < r4SumDiff5 n A x
    · exact hr
    · exfalso
      have hle0 : r4SumDiff5 n A x <= 0 := by omega
      have hMnn : (0 : Int) <= (5 ^ n : Int) := by
        have : 0 <= ((5 ^ n : Nat) : Int) := Int.natCast_nonneg _
        simpa using this
      have hprod_le0 : (5 ^ n : Int) * r4SumDiff5 n A x <= 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hMnn hle0
      omega
  exact r4SumDiff5_pos_imp_4tuple n x A hr_pos

/-- Concrete non-subspace, non-coset-union witness set in `F_5^2`:
    `A = {(d0, d1) ∈ F_5^2 : d0 ∈ {0, 1, 2, 3}} \ {(0, 0)}` of cardinality 19. -/
def witnessA2 (x : Nat) : Bool := (x % 5 != 4) && (x != 0)

theorem witnessA2_card : setCard5 2 witnessA2 = 19 := by decide

theorem witnessA2_spec_10_ann_5 :
    ∀ gam : Fin 25, 10 <= Cyc5.galoisNorm (hatA5 2 witnessA2 gam.val) → f5Dot 2 gam.val 5 = 0 := by
  decide

/-- **NON-VACUITY OF `f5_bogolyubov_subspace_in_2A_sub_2A` ON `F_5^2`**:
    For `A = witnessA2` (`|A| = 19`, not a subspace and not closed under the
    annihilator subspace `V = {(0, y)}`) and `eta = 10`, the nonzero element
    `x = 5 = (0, 1) ∈ Ann(Spec_10(A))` satisfies all hypotheses of both
    `f5_bogolyubov_r4_lower_bound_corrected` and `f5_bogolyubov_subspace_in_2A_sub_2A`,
    yielding an explicit 4-tuple `(a1, a2, a3, a4) ∈ A^4` with `a1 + a2 - a3 - a4 = 5`. -/
theorem nonvacuity_f5_bogolyubov :
    witnessA2 0 = false ∧
    witnessA2 5 = true ∧
    setCard5 2 witnessA2 = 19 ∧
    inAnnihilator5 2 witnessA2 10 5 ∧
    (0 : Int) <= 10 ∧
    10 * ((5 ^ 2 : Int) - setCard5 2 witnessA2) < setCard5 2 witnessA2 * setCard5 2 witnessA2 * setCard5 2 witnessA2 ∧
    ∃ a1 a2 a3 a4 : Nat,
      a1 < 5 ^ 2 ∧ a2 < 5 ^ 2 ∧ a3 < 5 ^ 2 ∧ a4 < 5 ^ 2 ∧
      witnessA2 a1 = true ∧ witnessA2 a2 = true ∧ witnessA2 a3 = true ∧ witnessA2 a4 = true ∧
      f5Sub 2 (f5Add 2 a1 a2) (f5Add 2 a3 a4) = 5 := by
  have hcard : setCard5 2 witnessA2 = 19 := witnessA2_card
  have hann : inAnnihilator5 2 witnessA2 10 5 := by
    intro gam hgam hspec
    exact witnessA2_spec_10_ann_5 ⟨gam, hgam⟩ hspec
  have hthresh : 10 * ((5 ^ 2 : Int) - setCard5 2 witnessA2) <
      setCard5 2 witnessA2 * setCard5 2 witnessA2 * setCard5 2 witnessA2 := by
    rw [hcard]; omega
  refine ⟨rfl, rfl, hcard, hann, by omega, hthresh, ?_⟩
  exact f5_bogolyubov_subspace_in_2A_sub_2A 2 5 witnessA2 10 (by omega) hann (by omega)
    (by rw [hcard]; omega) hthresh

end Erdos142.F5Bogolyubov
