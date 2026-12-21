set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M030 — Exact `F_5^n` Gowers `U^3` Shift-Coupling & 2D Derivative-Graph Energy over `Z[ζ_5]`

- **Original atlas filename:** `F5_Gowers_U3_ShiftCoupling.lean`
- **Namespace:** `Erdos142.F5GowersU3Coupling`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to tactic, parser, and API issues (a redundant `refine` after
`simp [conj]` in `Cyc5.conj_conj`; a mismatched associativity `rw` in
`Cyc5.galoisNorm_mul_conj_eq_sq`; single-line `;` tactics parsed inside `by omega`;
base-case mismatches in `intFinSum_swap` and `c5FinSum_swap`; scalar-matching and
unfolded-`let` `rw` mismatches in `c5_trace_cauchy_schwarz2`; nonlinear mod-5
arithmetic in `f5Dot_add_right` and `f5Dot_neg_right`; unreduced `r % 5` and `(r + k) % 5`
cases in `c5FinSum_f5Add_eq` and `intFinSum_f5Add_eq`; a dead intermediate `rw` in
`f5_u3_spectrum_expansion`; and Lean 4.36.0's `Int.ofNat_pos` rename to
`Int.natCast_pos`). No mathematical defects were found in any of the 78 original
theorem statements. All 78 original theorems are proved verbatim without weakening
in standalone zero-import Lean 4.36.0 Core, accompanied by two general-dimension
supplementary theorems (`f5_gowers_u3_shift_coupling_sharp_const_one` and
`nonvacuity_f5_gowers_u3_large_graph_energy`) confirming exact sharpness of the
constant `16` and non-vacuity of all hypotheses for every dimension `n : Nat`.

**Exact formal boundary:** This module machine-checks the classical Gowers `U^3`
shift-coupling-to-2D-additive-energy step on `F_5^n` formulated algebraically over
the 5th cyclotomic integer ring `Z[ζ_5]` via `galoisNorm u = |u(ζ_5)|^2 + |u(ζ_5^2)|^2`:
(1) exact `Cyc5` ring/conjugation/trace identities and the 2D `Cyc5` trace
Cauchy-Schwarz inequality `c5_trace_cauchy_schwarz2`;
(2) `F_5^n` harmonic analysis (orthogonality, Fourier inversion, Galois-norm Parseval,
autocorrelation Fourier transform, and `U^2`-to-`ℓ^4` Galois-norm identity);
(3) the exact 4-corner Fourier expansion `f5_u3_spectrum_expansion` and 4th-moment
2D graph-energy identity `f5_psi_l4_eq_graphEnergy2D`;
(4) the sharp shift-coupling inequality
`S^4 <= 16 * 5^n * L2^4 * U3 * graphEnergy2D_f5`
(`f5_gowers_u3_shift_coupling_energy`, exact equality for `f ≡ 1`, `H ≡ true`,
`phi ≡ 0` in every dimension `n`); and
(5) the end-to-end argmax derivative-graph energy lower bound
`U3^3 <= 16 * (5^n)^5 * B^8 * L2^4 * graphEnergy2D_f5`
(`f5_gowers_u3_implies_large_graph_energy`).
Subsequent steps of the full `U^3(F_5^n)` inverse pipeline (Balog-Szemerédi-Gowers,
Freiman/Bogolyubov, symmetry argument, and quadratic-phase integration) and any
asymptotic `r_k(N)` bounds are external to this module.
-/

namespace Erdos142.F5GowersU3Coupling

/-! ### Part 1: Exact 5th Cyclotomic Ring `Z[ζ_5]`, Field Trace & 2D Trace Cauchy-Schwarz -/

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
def sub (u v : Cyc5) : Cyc5 := ⟨u.a0 - v.a0, u.a1 - v.a1, u.a2 - v.a2, u.a3 - v.a3⟩
def smul (c : Int) (u : Cyc5) : Cyc5 := ⟨c * u.a0, c * u.a1, c * u.a2, c * u.a3⟩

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

/-- Exact field trace `Tr_{Q(ζ_5)/Q}(u) = 4*a0 - a1 - a2 - a3`. -/
def tr (u : Cyc5) : Int := 4 * u.a0 - u.a1 - u.a2 - u.a3

/-- Exact Galois-averaged squared modulus `|u(ζ)|^2 + |u(ζ^2)|^2 = 2*(u*conj u).a0 - (u*conj u).a2`. -/
def galoisNorm (u : Cyc5) : Int :=
  let p := mul u (conj u)
  2 * p.a0 - p.a2

theorem add_zero (u : Cyc5) : add u zero = u := by
  cases u
  simp [add, zero]

theorem zero_add (u : Cyc5) : add zero u = u := by
  cases u
  simp [add, zero]

theorem add_comm (u v : Cyc5) : add u v = add v u := by
  cases u
  cases v
  simp [add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_zero (u : Cyc5) : mul u zero = zero := by
  cases u
  simp [mul, zero]

theorem zero_mul (u : Cyc5) : mul zero u = zero := by
  cases u
  simp [mul, zero]

theorem mul_comm (u v : Cyc5) : mul u v = mul v u := by
  cases u
  cases v
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc5) : mul (mul u v) w = mul u (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc5) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc5) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u
  cases v
  cases w
  simp [mul, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_add (u v : Cyc5) : conj (add u v) = add (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem conj_mul (u v : Cyc5) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u
  cases v
  simp [conj, mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (u : Cyc5) : conj (conj u) = u := by
  cases u
  simp [conj]

theorem tr_add (u v : Cyc5) : tr (add u v) = tr u + tr v := by
  cases u
  cases v
  simp [tr, add]
  omega

theorem tr_mul_conj_eq_2gnorm (u : Cyc5) : tr (mul u (conj u)) = 2 * galoisNorm u := by
  cases u
  unfold tr galoisNorm mul conj
  dsimp only
  grind

theorem tr_mul_conj_symm (u v : Cyc5) : tr (mul u (conj v)) = tr (mul v (conj u)) := by
  cases u
  cases v
  unfold tr mul conj
  dsimp only
  grind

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
    unfold galoisNorm mul conj
    dsimp only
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
    rw [conj_mul, conj_mul, conj_conj, mul_comm (conj u) u, mul_assoc u (conj u),
        ← mul_assoc (conj u) u (conj u), mul_comm (conj u) u, mul_assoc u (conj u) (conj u),
        ← mul_assoc u u]
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc5) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = galoisNorm (mul u (galois2 u)) := by
    cases u
    unfold galoisNorm mul conj galois2
    dsimp only
    grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

/-- Exact quadratic expansion of `tr ((A*u - B*v) * conj(A*u - B*v)) >= 0` for Cauchy-Schwarz. -/
theorem tr_lincomb_nonneg (A B : Int) (u v : Cyc5) :
    0 <= A * A * (2 * galoisNorm u) - 2 * A * B * tr (mul u (conj v)) + B * B * (2 * galoisNorm v) := by
  let w := sub (smul A u) (smul B v)
  have hnn : 0 <= 2 * galoisNorm w := by
    have := galoisNorm_nonneg w
    omega
  have hexp : 2 * galoisNorm w =
      A * A * (2 * galoisNorm u) - 2 * A * B * tr (mul u (conj v)) + B * B * (2 * galoisNorm v) := by
    cases u
    cases v
    unfold w sub smul tr galoisNorm mul conj
    dsimp only
    grind
  omega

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

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 5, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 5, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 5, Nat.mod_lt r2 (by omega)⟩
  dsimp only at hf
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

theorem zetaPow_conj_fin : ∀ r : Fin 5, conj (zetaPow r.val) = zetaPow (5 - r.val) := by
  decide

theorem zetaPow_conj (r : Nat) : conj (zetaPow r) = zetaPow (4 * r) := by
  have h1 := zetaPow_conj_fin ⟨r % 5, Nat.mod_lt r (by omega)⟩
  dsimp only at h1
  rw [zetaPow_mod] at h1
  rw [h1, ← zetaPow_mod (4 * r), ← zetaPow_mod (5 - r % 5)]
  have hm : (5 - r % 5) % 5 = (4 * r) % 5 := by omega
  rw [hm]

end Cyc5

/-! ### Part 2: Finite Sums, 2D `Cyc5` Trace Cauchy-Schwarz & `F_5^n` Harmonic Analysis -/

def indInt (b : Bool) : Int := if b then 1 else 0

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => Cyc5.zero
  | k + 1 => Cyc5.add (c5FinSum f k) (f k)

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

theorem intFinSum_nonneg {f : Nat → Int} :
    ∀ k, (∀ i, i < k → 0 <= f i) → 0 <= intFinSum f k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_nonneg k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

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
    cases c5FinSum f k
    cases c5FinSum g k
    cases f k
    cases g k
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

theorem c5FinSum_tr (f : Nat → Cyc5) :
    ∀ k, Cyc5.tr (c5FinSum f k) = intFinSum (fun i => Cyc5.tr (f i)) k
  | 0 => by simp [c5FinSum, intFinSum, Cyc5.tr, Cyc5.zero]
  | k + 1 => by
    simp only [c5FinSum, intFinSum, Cyc5.tr_add, c5FinSum_tr f k]

theorem c5FinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, c5FinSum (fun i => c5FinSum (fun j => F i j) k) m =
           c5FinSum (fun j => c5FinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [c5FinSum]
    rw [c5FinSum_zero]
  | m + 1, k => by
    simp only [c5FinSum]
    rw [c5FinSum_swap F m k,
        c5FinSum_add (fun j => c5FinSum (fun i => F i j) m) (fun j => F m j) k]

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

/-- **ZERO-INDUCTION 2D `Cyc5` TRACE CAUCHY-SCHWARZ INEQUALITY**:
    For ANY `U, V : Nat → Nat → Cyc5` and ANY `m, k : Nat`:
      `(∑_{i<m} ∑_{j<k} tr(U i j * conj(V i j)))^2 <= (∑_{i,j} 2*galoisNorm(U i j)) * (∑_{i,j} 2*galoisNorm(V i j))`. -/
theorem c5_trace_cauchy_schwarz2 (U V : Nat → Nat → Cyc5) (m k : Nat) :
    let Suu := intFinSum (fun i => intFinSum (fun j => 2 * Cyc5.galoisNorm (U i j)) k) m
    let Svv := intFinSum (fun i => intFinSum (fun j => 2 * Cyc5.galoisNorm (V i j)) k) m
    let Suv := intFinSum (fun i => intFinSum (fun j => Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j)))) k) m
    Suv * Suv <= Suu * Svv := by
  dsimp only
  let Suu := intFinSum (fun i => intFinSum (fun j => 2 * Cyc5.galoisNorm (U i j)) k) m
  let Svv := intFinSum (fun i => intFinSum (fun j => 2 * Cyc5.galoisNorm (V i j)) k) m
  let Suv := intFinSum (fun i => intFinSum (fun j => Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j)))) k) m
  have hSvv_nn : 0 <= Svv := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => by
    have := Cyc5.galoisNorm_nonneg (V i j)
    omega))
  have hdisc : ∀ A B : Int, 0 <= A * A * Suu - 2 * A * B * Suv + B * B * Svv := by
    intro A B
    have hsum_nn : 0 <= intFinSum (fun i => intFinSum (fun j =>
        A * A * (2 * Cyc5.galoisNorm (U i j)) - 2 * A * B * Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j))) +
        B * B * (2 * Cyc5.galoisNorm (V i j))) k) m :=
      intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => Cyc5.tr_lincomb_nonneg A B (U i j) (V i j)))
    have heval : intFinSum (fun i => intFinSum (fun j =>
        A * A * (2 * Cyc5.galoisNorm (U i j)) - 2 * A * B * Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j))) +
        B * B * (2 * Cyc5.galoisNorm (V i j))) k) m = A * A * Suu - 2 * A * B * Suv + B * B * Svv := by
      have h1 : ∀ i, i < m →
          intFinSum (fun j => A * A * (2 * Cyc5.galoisNorm (U i j)) - 2 * A * B * Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j))) +
                              B * B * (2 * Cyc5.galoisNorm (V i j))) k =
          A * A * intFinSum (fun j => 2 * Cyc5.galoisNorm (U i j)) k +
          (-(2 * A * B)) * intFinSum (fun j => Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j)))) k +
          B * B * intFinSum (fun j => 2 * Cyc5.galoisNorm (V i j)) k := by
        intro i _
        have hrew : ∀ j, j < k →
            A * A * (2 * Cyc5.galoisNorm (U i j)) - 2 * A * B * Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j))) +
            B * B * (2 * Cyc5.galoisNorm (V i j)) =
            (A * A * (2 * Cyc5.galoisNorm (U i j)) + (-(2 * A * B)) * Cyc5.tr (Cyc5.mul (U i j) (Cyc5.conj (V i j)))) +
            B * B * (2 * Cyc5.galoisNorm (V i j)) := fun j _ => by grind
        rw [intFinSum_congr k hrew, intFinSum_add, intFinSum_add,
            intFinSum_mul_left (A * A), intFinSum_mul_left (-(2 * A * B)), intFinSum_mul_left (B * B)]
      rw [intFinSum_congr m h1, intFinSum_add, intFinSum_add,
          intFinSum_mul_left (A * A), intFinSum_mul_left (-(2 * A * B)), intFinSum_mul_left (B * B)]
      change A * A * Suu + (-(2 * A * B)) * Suv + B * B * Svv = A * A * Suu - 2 * A * B * Suv + B * B * Svv
      grind
    rw [heval] at hsum_nn
    exact hsum_nn
  change Suv * Suv <= Suu * Svv
  by_cases hvv0 : Svv = 0
  · by_cases huv0 : Suv = 0
    · rw [huv0, hvv0]
      simp
    · exfalso
      have hSuu_nn : 0 <= Suu := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => by
        have := Cyc5.galoisNorm_nonneg (U i j)
        omega))
      by_cases hgt : 0 < Suv
      · have hc := hdisc 1 (Suu + 1)
        rw [hvv0] at hc
        have hm := Int.mul_le_mul_of_nonneg_left (by omega : 1 <= Suv) (by omega : 0 <= 2 * (Suu + 1))
        grind
      · have hc := hdisc 1 (-(Suu + 1))
        rw [hvv0] at hc
        have hneg : 1 <= -Suv := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 <= 2 * (Suu + 1))
        grind
  · have hvv_pos : 0 < Svv := by omega
    have hplug := hdisc Svv Suv
    have hre : Svv * Svv * Suu - 2 * Svv * Suv * Suv + Suv * Suv * Svv = Svv * (Suu * Svv - Suv * Suv) := by grind
    rw [hre] at hplug
    by_cases hle : Suv * Suv <= Suu * Svv
    · exact hle
    · exfalso
      have hm := Int.mul_neg_of_pos_of_neg hvv_pos (by omega : Suu * Svv - Suv * Suv < 0)
      omega

/-! ### Part 3: Base-5 Vector Space `F_5^n`, Fourier Transform & Gowers `U^2, U^3` -/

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
    cases f (5 * m)
    cases f (5 * m + 1)
    cases f (5 * m + 2)
    cases f (5 * m + 3)
    cases f (5 * m + 4)
    simp [Cyc5.add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h1 : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
    rw [h1]
    simp only [intFinSum]
    rw [intFinSum_base5_split f m]
    simp only [intFinSum]
    have h0 : 0 + 5 * m = 5 * m := by omega
    have h1' : 1 + 5 * m = 5 * m + 1 := by omega
    have h2' : 2 + 5 * m = 5 * m + 2 := by omega
    have h3' : 3 + 5 * m = 5 * m + 3 := by omega
    have h4' : 4 + 5 * m = 5 * m + 4 := by omega
    rw [h0, h1', h2', h3', h4']
    omega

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
    have := f5Add_lt n (x / 5) (y / 5)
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

private theorem mod5_dot_add_aux (a x y d1 d2 : Nat) :
    (a * ((x + y) % 5) + (d1 + d2) % 5) % 5 =
      ((a * x + d1) % 5 + (a * y + d2) % 5) % 5 := by
  have h1 : (a * ((x + y) % 5)) % 5 = (a * (x + y)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a * ((x + y) % 5) + (d1 + d2) % 5) % 5 = (a * (x + y) + (d1 + d2)) % 5 := by
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
  have h3 : ((a * x + d1) % 5 + (a * y + d2) % 5) % 5 = ((a * x + d1) + (a * y + d2)) % 5 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h2, h3]
  have heq : a * (x + y) + (d1 + d2) = (a * x + d1) + (a * y + d2) := by
    rw [Nat.mul_add]
    omega
  rw [heq]

theorem f5Dot_add_right : ∀ n a x y, f5Dot n a (f5Add n x y) = (f5Dot n a x + f5Dot n a y) % 5
  | 0, _, _, _ => rfl
  | n + 1, a, x, y => by
    simp only [f5Add, f5Dot]
    have hm : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by omega
    have hd : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by omega
    rw [hm, hd, f5Dot_add_right n (a / 5) (x / 5) (y / 5)]
    exact mod5_dot_add_aux (a % 5) (x % 5) (y % 5) (f5Dot n (a / 5) (x / 5)) (f5Dot n (a / 5) (y / 5))

private theorem mod5_dot_neg_aux (a x d : Nat) :
    (a * ((4 * x) % 5) + (4 * d) % 5) % 5 = (4 * ((a * x + d) % 5)) % 5 := by
  have h1 : (a * ((4 * x) % 5)) % 5 = (a * (4 * x)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (a * ((4 * x) % 5) + (4 * d) % 5) % 5 = (a * (4 * x) + 4 * d) % 5 := by
    rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
  have h3 : (4 * ((a * x + d) % 5)) % 5 = (4 * (a * x + d)) % 5 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2, h3]
  have heq : a * (4 * x) + 4 * d = 4 * (a * x + d) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  rw [heq]

theorem f5Dot_neg_right : ∀ n a x, f5Dot n a (f5Neg n x) = (4 * f5Dot n a x) % 5
  | 0, _, _ => rfl
  | n + 1, a, x => by
    simp only [f5Neg, f5Dot]
    have hm : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) % 5 = (5 - x % 5) % 5 := by omega
    have hd : ((5 - x % 5) % 5 + 5 * f5Neg n (x / 5)) / 5 = f5Neg n (x / 5) := by omega
    rw [hm, hd, f5Dot_neg_right n (a / 5) (x / 5)]
    have hx4 : (5 - x % 5) % 5 = (4 * (x % 5)) % 5 := by omega
    rw [hx4]
    exact mod5_dot_neg_aux (a % 5) (x % 5) (f5Dot n (a / 5) (x / 5))

theorem chi5_comm (n a x : Nat) : chi5 n a x = chi5 n x a := by
  unfold chi5
  rw [f5Dot_comm]

theorem chi5_add_right (n a x y : Nat) : chi5 n a (f5Add n x y) = Cyc5.mul (chi5 n a x) (chi5 n a y) := by
  unfold chi5
  rw [f5Dot_add_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]

theorem chi5_add_left (n a b x : Nat) : chi5 n (f5Add n a b) x = Cyc5.mul (chi5 n a x) (chi5 n b x) := by
  rw [chi5_comm, chi5_add_right, chi5_comm n x a, chi5_comm n x b]

theorem chi5_conj (n a x : Nat) : Cyc5.conj (chi5 n a x) = chi5 n a (f5Neg n x) := by
  unfold chi5
  rw [f5Dot_neg_right, Cyc5.zetaPow_mod, Cyc5.zetaPow_conj]

theorem chi5_sub_left (n a b x : Nat) : chi5 n (f5Sub n a b) x = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) := by
  rw [chi5_comm, chi5_comm n a x, chi5_comm n b x, f5Sub, chi5_add_right, chi5_conj]

theorem chi5_sub_right (n a x y : Nat) : chi5 n a (f5Sub n x y) = Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n a y)) := by
  rw [f5Sub, chi5_add_right, chi5_conj]

theorem c5FinSum_f5Add_eq :
    ∀ n (f : Nat → Cyc5) (t : Nat), c5FinSum (fun x => f (f5Add n x t)) (5 ^ n) = c5FinSum f (5 ^ n)
  | 0, f, t => by simp [c5FinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, c5FinSum_base5_split, c5FinSum_base5_split]
    have hin : ∀ r, r < 5 →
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
    rw [c5FinSum_congr 5 hin]
    let S : Nat → Cyc5 := fun r => c5FinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change c5FinSum (fun r => S ((r + t % 5) % 5)) 5 = c5FinSum S 5
    match ht with
    | Or.inl h0 =>
      simp only [h0, Nat.add_zero]
      apply c5FinSum_congr 5
      intro r hr
      have hrm : r % 5 = r := by omega
      rw [hrm]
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

theorem intFinSum_f5Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f5Add n x t)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, f, t => by simp [intFinSum, f5Add]
  | n + 1, f, t => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
    rw [h5, intFinSum_base5_split, intFinSum_base5_split]
    have hin : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) t)) (5 ^ n) =
        intFinSum (fun q => f ((r + t % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hc : ∀ q, q < 5 ^ n →
          f (f5Add (n + 1) (r + 5 * q) t) = f ((r + t % 5) % 5 + 5 * f5Add n q (t / 5)) := by
        intro q _
        simp only [f5Add]
        have hm : (r + 5 * q) % 5 = r := by omega
        have hd : (r + 5 * q) / 5 = q := by omega
        rw [hm, hd]
      rw [intFinSum_congr (5 ^ n) hc]
      exact intFinSum_f5Add_eq n (fun q => f ((r + t % 5) % 5 + 5 * q)) (t / 5)
    rw [intFinSum_congr 5 hin]
    let S : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have ht : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    change intFinSum (fun r => S ((r + t % 5) % 5)) 5 = intFinSum S 5
    match ht with
    | Or.inl h0 =>
      simp only [h0, Nat.add_zero]
      apply intFinSum_congr 5
      intro r hr
      have hrm : r % 5 = r := by omega
      rw [hrm]
    | Or.inr (Or.inl h1) =>
      simp only [h1, intFinSum, Nat.reduceAdd, Nat.reduceMod]
      omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, intFinSum, Nat.reduceAdd, Nat.reduceMod]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, intFinSum, Nat.reduceAdd, Nat.reduceMod]
      omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      simp only [h4, intFinSum, Nat.reduceAdd, Nat.reduceMod]
      omega

theorem chi5_sum_single_1d :
    ∀ d : Fin 5, c5FinSum (fun r => Cyc5.zetaPow (d.val * r)) 5 =
      if d.val = 0 then Cyc5.ofInt 5 else Cyc5.zero := by
  decide

theorem chi5_sum_single :
    ∀ n c, c < 5 ^ n → c5FinSum (fun x => chi5 n c x) (5 ^ n) =
      if c = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero
  | 0, c, hc => by
    have h0 : c = 0 := by
      simp at hc
      omega
    subst h0
    simp [c5FinSum, chi5, f5Dot, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.zero_add, Cyc5.one]
  | n + 1, c, hc => by
    have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by
      rw [Nat.pow_succ]
      omega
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
        simp only [hc0, ite_true, Cyc5.ofInt, Cyc5.mul]
        have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by
          rw [Int.pow_succ]
          grind
        simp [hp]
      · have hcn : c ≠ 0 := by omega
        simp [hcm, hcd, hcn, Cyc5.mul_zero]
    · have hcn : c ≠ 0 := by omega
      simp [hcm, hcn, Cyc5.zero_mul]

theorem f5_orthogonality (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    c5FinSum (fun x => Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x))) (5 ^ n) =
      if a = b then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero := by
  have hc : ∀ x, x < 5 ^ n →
      Cyc5.mul (chi5 n a x) (Cyc5.conj (chi5 n b x)) = chi5 n (f5Sub n a b) x :=
    fun x _ => (chi5_sub_left n a b x).symm
  rw [c5FinSum_congr (5 ^ n) hc, chi5_sum_single n (f5Sub n a b) (f5Add_lt n _ _)]
  by_cases hab : a = b
  · have h0 := (f5Sub_eq_zero_iff n a b ha hb).mpr hab
    rw [h0]
    simp [hab]
  · have hnz : f5Sub n a b ≠ 0 := fun h0 => hab ((f5Sub_eq_zero_iff n a b ha hb).mp h0)
    simp [hab, hnz]

def hat5 (n : Nat) (f : Nat → Cyc5) (gam : Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.mul (f x) (chi5 n gam x)) (5 ^ n)

def hat5Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc5 :=
  hat5 n (fun x => Cyc5.ofInt (f x)) gam

def f5Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f5Add n x h)

def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)

def f5Corr (n : Nat) (f : Nat → Int) (h : Nat) : Int := intFinSum (fun x => f5Deriv n f h x) (5 ^ n)

def U2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => f5Corr n f h * f5Corr n f h) (5 ^ n)

def U3_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f5 n (f5Deriv n f h)) (5 ^ n)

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
  rw [c5FinSum_congr (5 ^ n) h2,
      c5FinSum_indicator (fun y => Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (f y)) x (5 ^ n) hx]

theorem f5_parseval_galoisNorm (n : Nat) (f : Nat → Int) :
    intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) = 2 * (5 ^ n : Int) * L2_f5 n f := by
  have hpl : c5FinSum (fun gam => Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam))) (5 ^ n) =
             Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (L2_f5 n f)) := by
    unfold hat5Int
    have h1 : ∀ gam, gam < 5 ^ n →
        Cyc5.mul (hat5 n (fun x => Cyc5.ofInt (f x)) gam) (Cyc5.conj (hat5 n (fun x => Cyc5.ofInt (f x)) gam)) =
        c5FinSum (fun x => Cyc5.mul (Cyc5.conj (Cyc5.ofInt (f x))) (Cyc5.mul (hat5 n (fun y => Cyc5.ofInt (f y)) gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) := by
      intro gam _
      unfold hat5
      rw [c5FinSum_conj, ← c5FinSum_mul_left]
      apply c5FinSum_congr (5 ^ n)
      intro x _
      rw [Cyc5.conj_mul, ← Cyc5.mul_assoc,
          Cyc5.mul_comm (c5FinSum _ _) (Cyc5.conj (Cyc5.ofInt (f x))), Cyc5.mul_assoc]
    rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
    have h2 : ∀ x, x < 5 ^ n →
        c5FinSum (fun gam => Cyc5.mul (Cyc5.conj (Cyc5.ofInt (f x))) (Cyc5.mul (hat5 n (fun y => Cyc5.ofInt (f y)) gam) (Cyc5.conj (chi5 n gam x)))) (5 ^ n) =
        Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (f x * f x)) := by
      intro x hx
      rw [c5FinSum_mul_left, f5_inversion n x _ hx, Cyc5.mul_comm (Cyc5.conj (Cyc5.ofInt (f x))), Cyc5.mul_assoc]
      congr 1
      simp [Cyc5.ofInt, Cyc5.conj, Cyc5.mul]
    rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_left]
    congr 1
    unfold L2_f5
    have haux : ∀ k, c5FinSum (fun x => Cyc5.ofInt (f x * f x)) k = Cyc5.ofInt (intFinSum (fun x => f x * f x) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c5FinSum, intFinSum]
        rw [ihr]
        simp [Cyc5.ofInt, Cyc5.add]
    exact haux (5 ^ n)
  have htr := congrArg Cyc5.tr hpl
  rw [c5FinSum_tr] at htr
  have hl : intFinSum (fun gam => Cyc5.tr (Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam)))) (5 ^ n) =
            2 * intFinSum (fun gam => Cyc5.galoisNorm (hat5Int n f gam)) (5 ^ n) := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro gam _
    exact Cyc5.tr_mul_conj_eq_2gnorm _
  rw [hl] at htr
  unfold Cyc5.ofInt Cyc5.mul Cyc5.tr at htr
  dsimp only at htr
  have hmul : 4 * ((5 ^ n : Int) * L2_f5 n f) = 2 * (2 * (5 ^ n : Int) * L2_f5 n f) := by grind
  omega

theorem f5_corr_hat (n gam : Nat) (f : Nat → Int) :
    hat5Int n (f5Corr n f) gam = Cyc5.mul (hat5Int n f gam) (Cyc5.conj (hat5Int n f gam)) := by
  have hcorr_c5 : ∀ h, Cyc5.ofInt (f5Corr n f h) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.ofInt (f (f5Add n x h)))) (5 ^ n) := by
    intro h
    unfold f5Corr f5Deriv
    have haux : ∀ k, Cyc5.ofInt (intFinSum (fun x => f x * f (f5Add n x h)) k) =
        c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.ofInt (f (f5Add n x h)))) k := by
      intro k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [intFinSum, c5FinSum]
        rw [← ihr]
        simp [Cyc5.ofInt, Cyc5.mul, Cyc5.add]
    exact haux (5 ^ n)
  unfold hat5Int hat5
  have h1 : ∀ h, h < 5 ^ n →
      Cyc5.mul (Cyc5.ofInt (f5Corr n f h)) (chi5 n gam h) =
      c5FinSum (fun x => Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
                                  (Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h)))) (5 ^ n) := by
    intro h hh
    rw [hcorr_c5 h, ← c5FinSum_mul_right]
    apply c5FinSum_congr (5 ^ n)
    intro x _
    have hchi : Cyc5.mul (Cyc5.conj (chi5 n gam x)) (chi5 n gam (f5Add n x h)) = chi5 n gam h := by
      rw [chi5_conj, ← chi5_add_right, ← f5Add_assoc, f5Add_comm n (f5Neg n x) x, f5Add_neg_self,
          f5Add_comm, f5Add_zero_right n h hh]
    rw [← hchi, Cyc5.mul_assoc (Cyc5.ofInt (f x)), Cyc5.mul_comm (Cyc5.ofInt (f (f5Add n x h))),
        Cyc5.mul_assoc (Cyc5.conj (chi5 n gam x)), Cyc5.mul_comm (chi5 n gam (f5Add n x h)),
        ← Cyc5.mul_assoc (Cyc5.ofInt (f x))]
  rw [c5FinSum_congr (5 ^ n) h1, c5FinSum_swap]
  have h2 : ∀ x, x < 5 ^ n →
      c5FinSum (fun h => Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
                                  (Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h)))) (5 ^ n) =
      Cyc5.mul (Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.conj (chi5 n gam x)))
               (c5FinSum (fun y => Cyc5.mul (Cyc5.ofInt (f y)) (chi5 n gam y)) (5 ^ n)) := by
    intro x _
    rw [c5FinSum_mul_left]
    have hc : (fun h => Cyc5.mul (Cyc5.ofInt (f (f5Add n x h))) (chi5 n gam (f5Add n x h))) =
              (fun h => Cyc5.mul (Cyc5.ofInt (f (f5Add n h x))) (chi5 n gam (f5Add n h x))) := by
      funext h
      rw [f5Add_comm]
    rw [hc, c5FinSum_f5Add_eq n (fun y => Cyc5.mul (Cyc5.ofInt (f y)) (chi5 n gam y)) x]
  rw [c5FinSum_congr (5 ^ n) h2, c5FinSum_mul_right, Cyc5.mul_comm, c5FinSum_conj]
  congr 1
  apply c5FinSum_congr (5 ^ n)
  intro x _
  rw [Cyc5.conj_mul]
  simp [Cyc5.ofInt, Cyc5.conj]

theorem f5_autocorr_fourier (n h : Nat) (g : Nat → Int) (hh : h < 5 ^ n) :
    Cyc5.ofInt ((5 ^ n : Int) * f5Corr n g h) =
      c5FinSum (fun xi => Cyc5.mul (Cyc5.mul (hat5Int n g xi) (Cyc5.conj (hat5Int n g xi))) (Cyc5.conj (chi5 n xi h))) (5 ^ n) := by
  have hinv := f5_inversion n h (fun z => Cyc5.ofInt (f5Corr n g z)) hh
  have heq : Cyc5.mul (Cyc5.ofInt (5 ^ n : Int)) (Cyc5.ofInt (f5Corr n g h)) =
             Cyc5.ofInt ((5 ^ n : Int) * f5Corr n g h) := by
    simp [Cyc5.ofInt, Cyc5.mul]
  rw [heq] at hinv
  rw [← hinv]
  apply c5FinSum_congr (5 ^ n)
  intro xi _
  rw [← f5_corr_hat n xi g]
  rfl

theorem f5_u2_eq_galois_l4 (n : Nat) (f : Nat → Int) :
    intFinSum (fun xi => Cyc5.galoisNorm (Cyc5.mul (hat5Int n f xi) (hat5Int n f xi))) (5 ^ n) =
      2 * (5 ^ n : Int) * U2_f5 n f := by
  have hp := f5_parseval_galoisNorm n (f5Corr n f)
  change intFinSum (fun xi => Cyc5.galoisNorm (hat5Int n (f5Corr n f) xi)) (5 ^ n) =
    2 * (5 ^ n : Int) * U2_f5 n f at hp
  rw [← hp]
  apply intFinSum_congr (5 ^ n)
  intro xi _
  rw [f5_corr_hat n xi f, Cyc5.galoisNorm_mul_conj_eq_sq]

/-! ### Part 4: Exact `F_5^n` 4-Corner Expansion, 2D Graph Energy & Main M03 Theorems -/

def shiftSpecSum5 (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat) : Int :=
  intFinSum (fun h => indInt (H h) * Cyc5.galoisNorm (hat5Int n (f5Deriv n f h) (phi h))) (5 ^ n)

def psi5 (n : Nat) (H : Nat → Bool) (phi : Nat → Nat) (a xi : Nat) : Cyc5 :=
  c5FinSum (fun h => if H h then Cyc5.mul (chi5 n (phi h) a) (Cyc5.conj (chi5 n xi h)) else Cyc5.zero) (5 ^ n)

/-- Exact 2D additive quadruple energy of `Γ_φ = {(h, φ h) : h ∈ H}` on `F_5^n × F_5^n`. -/
def graphEnergy2D_f5 (n : Nat) (H : Nat → Bool) (phi : Nat → Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
    if H h1 && H h2 && H h3 && H h4 &&
       decide (f5Add n h1 h2 = f5Add n h3 h4) &&
       decide (f5Add n (phi h1) (phi h2) = f5Add n (phi h3) (phi h4))
    then 1 else 0) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)

/-- **LEMMA 1 (EXACT `F_5^n` 4-CORNER SYMMETRY & FOURIER EXPANSION IN `Z[ζ_5]`)**. -/
theorem f5_u3_spectrum_expansion (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat) :
    2 * (5 ^ n : Int) * shiftSpecSum5 n f H phi =
      intFinSum (fun a => intFinSum (fun xi =>
        Cyc5.tr (Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi)))
                          (psi5 n H phi a xi))) (5 ^ n)) (5 ^ n) := by
  have hc5_eq :
      Cyc5.mul (Cyc5.ofInt (5 ^ n : Int))
        (c5FinSum (fun h => if H h then Cyc5.mul (hat5Int n (f5Deriv n f h) (phi h)) (Cyc5.conj (hat5Int n (f5Deriv n f h) (phi h))) else Cyc5.zero) (5 ^ n)) =
      c5FinSum (fun a => c5FinSum (fun xi =>
        Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi)))
                 (psi5 n H phi a xi)) (5 ^ n)) (5 ^ n) := by
    have h4c_hat : ∀ h, h < 5 ^ n →
        Cyc5.mul (hat5Int n (f5Deriv n f h) (phi h)) (Cyc5.conj (hat5Int n (f5Deriv n f h) (phi h))) =
        c5FinSum (fun a => Cyc5.mul (Cyc5.ofInt (f5Corr n (f5Deriv n f a) h)) (chi5 n (phi h) a)) (5 ^ n) := by
      intro h _
      rw [← f5_corr_hat n (phi h) (f5Deriv n f h)]
      unfold hat5Int hat5
      apply c5FinSum_congr (5 ^ n)
      intro a _
      congr 1
      dsimp only
      congr 1
      unfold f5Corr f5Deriv
      apply intFinSum_congr (5 ^ n)
      intro x _
      have hm : f5Add n (f5Add n x a) h = f5Add n (f5Add n x h) a := by
        rw [f5Add_assoc, f5Add_comm n a h, ← f5Add_assoc]
      rw [hm]
      grind
    rw [← c5FinSum_mul_left]
    have hstep1 :
        c5FinSum (fun h => Cyc5.mul (Cyc5.ofInt (5 ^ n : Int))
          (if H h then Cyc5.mul (hat5Int n (f5Deriv n f h) (phi h)) (Cyc5.conj (hat5Int n (f5Deriv n f h) (phi h))) else Cyc5.zero)) (5 ^ n) =
        c5FinSum (fun h => c5FinSum (fun a =>
          if H h then Cyc5.mul (Cyc5.ofInt ((5 ^ n : Int) * f5Corr n (f5Deriv n f a) h)) (chi5 n (phi h) a) else Cyc5.zero) (5 ^ n)) (5 ^ n) := by
      apply c5FinSum_congr (5 ^ n)
      intro h hh
      cases H h
      · simp [Cyc5.mul_zero, c5FinSum_zero]
      · simp only [ite_true]
        rw [h4c_hat h hh, ← c5FinSum_mul_left]
        apply c5FinSum_congr (5 ^ n)
        intro a _
        rw [← Cyc5.mul_assoc]
        congr 1
        simp [Cyc5.ofInt, Cyc5.mul]
    rw [hstep1, c5FinSum_swap]
    apply c5FinSum_congr (5 ^ n)
    intro a _
    have hstep2 :
        c5FinSum (fun h => if H h then Cyc5.mul (Cyc5.ofInt ((5 ^ n : Int) * f5Corr n (f5Deriv n f a) h)) (chi5 n (phi h) a) else Cyc5.zero) (5 ^ n) =
        c5FinSum (fun h => c5FinSum (fun xi =>
          Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi)))
                   (if H h then Cyc5.mul (chi5 n (phi h) a) (Cyc5.conj (chi5 n xi h)) else Cyc5.zero)) (5 ^ n)) (5 ^ n) := by
      apply c5FinSum_congr (5 ^ n)
      intro h hh
      cases H h
      · simp only [Bool.false_eq_true, ite_false]
        have hz : c5FinSum (fun xi => Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi))) Cyc5.zero) (5 ^ n) = Cyc5.zero := by
          rw [c5FinSum_congr (5 ^ n) (fun _ _ => Cyc5.mul_zero _), c5FinSum_zero]
        exact hz.symm
      · simp only [ite_true]
        rw [f5_autocorr_fourier n h (f5Deriv n f a) hh, ← c5FinSum_mul_right]
        apply c5FinSum_congr (5 ^ n)
        intro xi _
        rw [Cyc5.mul_assoc, Cyc5.mul_comm (Cyc5.conj (chi5 n xi h))]
    rw [hstep2, c5FinSum_swap]
    apply c5FinSum_congr (5 ^ n)
    intro xi _
    rw [c5FinSum_mul_left]
    rfl
  have htr := congrArg Cyc5.tr hc5_eq
  rw [c5FinSum_tr] at htr
  have hrhs_tr :
      intFinSum (fun a => Cyc5.tr (c5FinSum (fun xi =>
        Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi))) (psi5 n H phi a xi)) (5 ^ n))) (5 ^ n) =
      intFinSum (fun a => intFinSum (fun xi =>
        Cyc5.tr (Cyc5.mul (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (Cyc5.conj (hat5Int n (f5Deriv n f a) xi))) (psi5 n H phi a xi))) (5 ^ n)) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro a _
    exact c5FinSum_tr _ (5 ^ n)
  rw [hrhs_tr] at htr
  rw [← htr]
  have htr_scale : ∀ (c : Int) (z : Cyc5), Cyc5.tr (Cyc5.mul (Cyc5.ofInt c) z) = c * Cyc5.tr z := by
    intro c z
    cases z
    simp [Cyc5.ofInt, Cyc5.mul, Cyc5.tr]
    grind
  rw [htr_scale, c5FinSum_tr]
  unfold shiftSpecSum5
  have hfin : ∀ k, (5 ^ n : Int) * intFinSum (fun h => Cyc5.tr (if H h then Cyc5.mul (hat5Int n (f5Deriv n f h) (phi h)) (Cyc5.conj (hat5Int n (f5Deriv n f h) (phi h))) else Cyc5.zero)) k =
                   2 * (5 ^ n : Int) * intFinSum (fun h => indInt (H h) * Cyc5.galoisNorm (hat5Int n (f5Deriv n f h) (phi h))) k := by
    intro k
    have hin : intFinSum (fun h => Cyc5.tr (if H h then Cyc5.mul (hat5Int n (f5Deriv n f h) (phi h)) (Cyc5.conj (hat5Int n (f5Deriv n f h) (phi h))) else Cyc5.zero)) k =
               2 * intFinSum (fun h => indInt (H h) * Cyc5.galoisNorm (hat5Int n (f5Deriv n f h) (phi h))) k := by
      rw [← intFinSum_mul_left]
      apply intFinSum_congr k
      intro h _
      cases H h
      · simp [indInt, Cyc5.tr, Cyc5.zero]
      · simp [indInt, Cyc5.tr_mul_conj_eq_2gnorm]
    rw [hin]
    grind
  exact (hfin (5 ^ n)).symm

/-- **LEMMA 2 (EXACT 4TH-MOMENT 2D GRAPH-ENERGY IDENTITY ON `F_5^n × F_5^n`)**:
    `∑_{a, ξ} galoisNorm (psi5^2) = 2 * (5^n)^2 * graphEnergy2D_f5 n H phi`. -/
theorem f5_psi_l4_eq_graphEnergy2D (n : Nat) (H : Nat → Bool) (phi : Nat → Nat)
    (hphi : ∀ h, h < 5 ^ n → phi h < 5 ^ n) :
    intFinSum (fun a => intFinSum (fun xi =>
      Cyc5.galoisNorm (Cyc5.mul (psi5 n H phi a xi) (psi5 n H phi a xi))) (5 ^ n)) (5 ^ n) =
    2 * ((5 ^ n : Int) * (5 ^ n : Int)) * graphEnergy2D_f5 n H phi := by
  have _ := hphi
  let M := 5 ^ n
  let term : Nat → Nat → Nat → Nat → Nat → Nat → Cyc5 := fun a xi h1 h2 h3 h4 =>
    if H h1 && H h2 && H h3 && H h4 then
      Cyc5.mul (chi5 n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) a)
               (Cyc5.conj (chi5 n (f5Sub n (f5Add n h1 h2) (f5Add n h3 h4)) xi))
    else Cyc5.zero
  have hc5_sum :
      c5FinSum (fun a => c5FinSum (fun xi =>
        Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                 (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))) M) M =
      Cyc5.ofInt (((5 ^ n : Int) * (5 ^ n : Int)) * graphEnergy2D_f5 n H phi) := by
    have hexp : ∀ a xi, a < M → xi < M →
        Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                 (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi))) =
        c5FinSum (fun h1 => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          term a xi h1 h2 h3 h4) M) M) M) M := by
      intro a xi _ _
      let g : Nat → Cyc5 := fun h => if H h then Cyc5.mul (chi5 n (phi h) a) (Cyc5.conj (chi5 n xi h)) else Cyc5.zero
      have hre_psi : Cyc5.mul (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M)))
                              (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M))) =
                     Cyc5.mul (Cyc5.mul (c5FinSum g M) (c5FinSum g M))
                              (Cyc5.mul (Cyc5.conj (c5FinSum g M)) (Cyc5.conj (c5FinSum g M))) := by
        rw [Cyc5.mul_assoc, Cyc5.mul_comm (Cyc5.conj (c5FinSum g M)), Cyc5.mul_assoc,
            ← Cyc5.mul_assoc (c5FinSum g M) (c5FinSum g M)]
      change Cyc5.mul (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M)))
                      (Cyc5.mul (c5FinSum g M) (Cyc5.conj (c5FinSum g M))) = _
      rw [hre_psi, c5FinSum_conj]
      rw [← c5FinSum_mul_right, ← c5FinSum_mul_right]
      have h1 : ∀ h1, h1 < M →
          Cyc5.mul (Cyc5.mul (g h1) (c5FinSum g M)) (Cyc5.mul (c5FinSum (fun h => Cyc5.conj (g h)) M) (c5FinSum (fun h => Cyc5.conj (g h)) M)) =
          c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 => term a xi h1 h2 h3 h4) M) M) M := by
        intro h1 _
        rw [← c5FinSum_mul_left, ← c5FinSum_mul_right]
        apply c5FinSum_congr M
        intro h2 _
        rw [← c5FinSum_mul_right, ← c5FinSum_mul_left]
        apply c5FinSum_congr M
        intro h3 _
        rw [← c5FinSum_mul_left, ← c5FinSum_mul_left]
        apply c5FinSum_congr M
        intro h4 _
        unfold g term
        have hcz : Cyc5.conj Cyc5.zero = Cyc5.zero := by simp [Cyc5.conj, Cyc5.zero]
        cases H h1 <;> cases H h2 <;> cases H h3 <;> cases H h4 <;>
          simp [Cyc5.mul_zero, Cyc5.zero_mul, hcz]
        have hc1 : chi5 n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) a =
                   Cyc5.mul (Cyc5.mul (chi5 n (phi h1) a) (chi5 n (phi h2) a))
                            (Cyc5.mul (Cyc5.conj (chi5 n (phi h3) a)) (Cyc5.conj (chi5 n (phi h4) a))) := by
          rw [chi5_sub_left, chi5_add_left, chi5_add_left, Cyc5.conj_mul]
        have hc2 : Cyc5.conj (chi5 n (f5Sub n (f5Add n h1 h2) (f5Add n h3 h4)) xi) =
                   Cyc5.mul (Cyc5.mul (Cyc5.conj (chi5 n xi h1)) (Cyc5.conj (chi5 n xi h2)))
                            (Cyc5.mul (chi5 n xi h3) (chi5 n xi h4)) := by
          rw [chi5_sub_left, chi5_add_left, chi5_add_left, Cyc5.conj_mul, Cyc5.conj_mul, Cyc5.conj_conj,
              chi5_comm n h1 xi, chi5_comm n h2 xi, chi5_comm n h3 xi, chi5_comm n h4 xi]
        rw [hc1, hc2, Cyc5.conj_mul, Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.conj_conj]
        let A1 := chi5 n (phi h1) a
        let A2 := chi5 n (phi h2) a
        let A3 := Cyc5.conj (chi5 n (phi h3) a)
        let A4 := Cyc5.conj (chi5 n (phi h4) a)
        let B1 := Cyc5.conj (chi5 n xi h1)
        let B2 := Cyc5.conj (chi5 n xi h2)
        let B3 := chi5 n xi h3
        let B4 := chi5 n xi h4
        show Cyc5.mul (Cyc5.mul (Cyc5.mul A1 B1) (Cyc5.mul A2 B2)) (Cyc5.mul (Cyc5.mul A3 B3) (Cyc5.mul A4 B4)) =
             Cyc5.mul (Cyc5.mul (Cyc5.mul A1 A2) (Cyc5.mul A3 A4)) (Cyc5.mul (Cyc5.mul B1 B2) (Cyc5.mul B3 B4))
        have h4m : ∀ x1 y1 x2 y2 : Cyc5,
            Cyc5.mul (Cyc5.mul x1 y1) (Cyc5.mul x2 y2) = Cyc5.mul (Cyc5.mul x1 x2) (Cyc5.mul y1 y2) := by
          intro x1 y1 x2 y2
          rw [Cyc5.mul_assoc x1 y1, ← Cyc5.mul_assoc y1 x2 y2, Cyc5.mul_comm y1 x2,
              Cyc5.mul_assoc x2 y1 y2, ← Cyc5.mul_assoc x1 x2]
        rw [h4m A1 B1 A2 B2, h4m A3 B3 A4 B4,
            h4m (Cyc5.mul A1 A2) (Cyc5.mul B1 B2) (Cyc5.mul A3 A4) (Cyc5.mul B3 B4)]
      exact c5FinSum_congr M h1
    have hrew :
        c5FinSum (fun a => c5FinSum (fun xi =>
          Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                   (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))) M) M =
        c5FinSum (fun a => c5FinSum (fun xi =>
          c5FinSum (fun h1 => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
            term a xi h1 h2 h3 h4) M) M) M) M) M) M := by
      apply c5FinSum_congr M
      intro a ha
      apply c5FinSum_congr M
      intro xi hxi
      exact hexp a xi ha hxi
    rw [hrew]
    have hsw_xi : ∀ a, a < M →
        c5FinSum (fun xi => c5FinSum (fun h1 => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          term a xi h1 h2 h3 h4) M) M) M) M) M =
        c5FinSum (fun h1 => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          c5FinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M := by
      intro a _
      rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro h1 _; rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro h2 _; rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro h3 _; rw [c5FinSum_swap]
    rw [c5FinSum_congr M hsw_xi, c5FinSum_swap]
    have hsw_a : ∀ h1, h1 < M →
        c5FinSum (fun a => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          c5FinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M =
        c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          c5FinSum (fun a => c5FinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M := by
      intro h1 _
      rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro h2 _; rw [c5FinSum_swap]
      apply c5FinSum_congr M; intro h3 _; rw [c5FinSum_swap]
    rw [c5FinSum_congr M hsw_a]
    have hinner : ∀ h1 h2 h3 h4, h1 < M → h2 < M → h3 < M → h4 < M →
        c5FinSum (fun a => c5FinSum (fun xi => term a xi h1 h2 h3 h4) M) M =
        Cyc5.ofInt (((5 ^ n : Int) * (5 ^ n : Int)) *
          (if H h1 && H h2 && H h3 && H h4 &&
              decide (f5Add n h1 h2 = f5Add n h3 h4) &&
              decide (f5Add n (phi h1) (phi h2) = f5Add n (phi h3) (phi h4))
           then 1 else 0)) := by
      intro h1 h2 h3 h4 _ _ _ _
      cases hH : (H h1 && H h2 && H h3 && H h4)
      · unfold term
        simp only [hH, Bool.false_eq_true, ite_false, Bool.false_and, Int.mul_zero]
        rw [c5FinSum_zero, c5FinSum_zero]
        rfl
      · unfold term
        simp only [hH, ite_true, Bool.true_and]
        have hxi_e : ∀ a, a < M →
            c5FinSum (fun xi => Cyc5.mul (chi5 n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) a)
                                         (Cyc5.conj (chi5 n (f5Sub n (f5Add n h1 h2) (f5Add n h3 h4)) xi))) M =
            Cyc5.mul (chi5 n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) a)
                     (if f5Add n h1 h2 = f5Add n h3 h4 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero) := by
          intro a _
          rw [c5FinSum_mul_left, ← c5FinSum_conj]
          have hsum1 : c5FinSum (fun xi => chi5 n (f5Sub n (f5Add n h1 h2) (f5Add n h3 h4)) xi) M =
              if f5Sub n (f5Add n h1 h2) (f5Add n h3 h4) = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero :=
            chi5_sum_single n (f5Sub n (f5Add n h1 h2) (f5Add n h3 h4)) (f5Add_lt n _ _)
          rw [hsum1]
          by_cases heq : f5Add n h1 h2 = f5Add n h3 h4
          · have h0 := (f5Sub_eq_zero_iff n (f5Add n h1 h2) (f5Add n h3 h4) (f5Add_lt n _ _) (f5Add_lt n _ _)).mpr heq
            rw [h0]
            simp [heq, Cyc5.ofInt, Cyc5.conj]
          · have hnz : f5Sub n (f5Add n h1 h2) (f5Add n h3 h4) ≠ 0 :=
              fun h0 => heq ((f5Sub_eq_zero_iff n (f5Add n h1 h2) (f5Add n h3 h4) (f5Add_lt n _ _) (f5Add_lt n _ _)).mp h0)
            simp [heq, hnz, Cyc5.conj, Cyc5.zero]
        rw [c5FinSum_congr M hxi_e, c5FinSum_mul_right]
        have hsum2 : c5FinSum (fun a => chi5 n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) a) M =
            if f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4)) = 0 then Cyc5.ofInt (5 ^ n : Int) else Cyc5.zero :=
          chi5_sum_single n (f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4))) (f5Add_lt n _ _)
        rw [hsum2]
        by_cases hH_eq : f5Add n h1 h2 = f5Add n h3 h4
        · by_cases hP_eq : f5Add n (phi h1) (phi h2) = f5Add n (phi h3) (phi h4)
          · have h0 := (f5Sub_eq_zero_iff n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4)) (f5Add_lt n _ _) (f5Add_lt n _ _)).mpr hP_eq
            rw [h0]
            simp [hH_eq, hP_eq, Cyc5.ofInt, Cyc5.mul]
          · have hnz : f5Sub n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4)) ≠ 0 :=
              fun h0 => hP_eq ((f5Sub_eq_zero_iff n (f5Add n (phi h1) (phi h2)) (f5Add n (phi h3) (phi h4)) (f5Add_lt n _ _) (f5Add_lt n _ _)).mp h0)
            simp only [hH_eq, hP_eq, hnz, decide_true, decide_false, Bool.true_and, ite_true, ite_false, Cyc5.zero_mul]
            rfl
        · simp only [hH_eq, decide_false, Bool.false_and, ite_false, Cyc5.mul_zero]
          rfl
    have hpull_ofInt : ∀ (F : Nat → Int) k, c5FinSum (fun i => Cyc5.ofInt (F i)) k = Cyc5.ofInt (intFinSum F k) := by
      intro F k
      induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [c5FinSum, intFinSum]
        rw [ihr]
        simp [Cyc5.ofInt, Cyc5.add]
    have h4eval :
        c5FinSum (fun h1 => c5FinSum (fun h2 => c5FinSum (fun h3 => c5FinSum (fun h4 =>
          c5FinSum (fun a => c5FinSum (fun xi => term a xi h1 h2 h3 h4) M) M) M) M) M) M =
        Cyc5.ofInt (intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
          ((5 ^ n : Int) * (5 ^ n : Int)) *
          (if H h1 && H h2 && H h3 && H h4 &&
              decide (f5Add n h1 h2 = f5Add n h3 h4) &&
              decide (f5Add n (phi h1) (phi h2) = f5Add n (phi h3) (phi h4))
           then 1 else 0)) M) M) M) M) := by
      rw [← hpull_ofInt]; apply c5FinSum_congr M; intro h1 hh1
      rw [← hpull_ofInt]; apply c5FinSum_congr M; intro h2 hh2
      rw [← hpull_ofInt]; apply c5FinSum_congr M; intro h3 hh3
      rw [← hpull_ofInt]; apply c5FinSum_congr M; intro h4 hh4
      exact hinner h1 h2 h3 h4 hh1 hh2 hh3 hh4
    rw [h4eval]
    congr 1
    unfold graphEnergy2D_f5
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro h1 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro h2 _
    rw [← intFinSum_mul_left]; apply intFinSum_congr M; intro h3 _
    rw [← intFinSum_mul_left]
  have htr := congrArg Cyc5.tr hc5_sum
  rw [c5FinSum_tr] at htr
  have hl : intFinSum (fun a => Cyc5.tr (c5FinSum (fun xi =>
              Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                       (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))) M)) M =
            2 * intFinSum (fun a => intFinSum (fun xi =>
              Cyc5.galoisNorm (Cyc5.mul (psi5 n H phi a xi) (psi5 n H phi a xi))) M) M := by
    rw [← intFinSum_mul_left]
    apply intFinSum_congr M
    intro a _
    rw [c5FinSum_tr, ← intFinSum_mul_left]
    apply intFinSum_congr M
    intro xi _
    have hc_eq : Cyc5.conj (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi))) =
                 Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)) := by
      rw [Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_comm]
    have hstep : Cyc5.tr (Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                                   (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))) =
                 Cyc5.tr (Cyc5.mul (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi)))
                                   (Cyc5.conj (Cyc5.mul (psi5 n H phi a xi) (Cyc5.conj (psi5 n H phi a xi))))) := by
      rw [hc_eq]
    rw [hstep, Cyc5.tr_mul_conj_eq_2gnorm, Cyc5.galoisNorm_mul_conj_eq_sq]
  rw [hl] at htr
  unfold Cyc5.ofInt Cyc5.tr at htr
  dsimp only [M] at htr
  have hmul : 4 * (((5 ^ n : Int) * (5 ^ n : Int)) * graphEnergy2D_f5 n H phi) =
              2 * (2 * ((5 ^ n : Int) * (5 ^ n : Int)) * graphEnergy2D_f5 n H phi) := by grind
  omega

theorem sum_deriv_galoisNorm_eq (n : Nat) (f : Nat → Int) :
    intFinSum (fun a => intFinSum (fun xi => Cyc5.galoisNorm (hat5Int n (f5Deriv n f a) xi)) (5 ^ n)) (5 ^ n) =
      2 * (5 ^ n : Int) * (L2_f5 n f * L2_f5 n f) := by
  have h1 : ∀ a, a < 5 ^ n →
      intFinSum (fun xi => Cyc5.galoisNorm (hat5Int n (f5Deriv n f a) xi)) (5 ^ n) =
      2 * (5 ^ n : Int) * L2_f5 n (f5Deriv n f a) := fun a _ => f5_parseval_galoisNorm n (f5Deriv n f a)
  rw [intFinSum_congr (5 ^ n) h1, intFinSum_mul_left]
  have h2 : intFinSum (fun a => L2_f5 n (f5Deriv n f a)) (5 ^ n) = L2_f5 n f * L2_f5 n f := by
    unfold L2_f5 f5Deriv
    rw [intFinSum_swap]
    have hin : ∀ x, x < 5 ^ n →
        intFinSum (fun a => (f x * f (f5Add n x a)) * (f x * f (f5Add n x a))) (5 ^ n) =
        (f x * f x) * intFinSum (fun y => f y * f y) (5 ^ n) := by
      intro x _
      have hc : ∀ a, a < 5 ^ n →
          (f x * f (f5Add n x a)) * (f x * f (f5Add n x a)) =
          (f x * f x) * (f (f5Add n a x) * f (f5Add n a x)) := by
        intro a _
        rw [f5Add_comm n x a]
        grind
      rw [intFinSum_congr (5 ^ n) hc, intFinSum_mul_left, intFinSum_f5Add_eq n (fun y => f y * f y) x]
    rw [intFinSum_congr (5 ^ n) hin, intFinSum_mul_right]
  rw [h2]

theorem sum_deriv_galoisNorm_l4_eq (n : Nat) (f : Nat → Int) :
    intFinSum (fun a => intFinSum (fun xi => Cyc5.galoisNorm (Cyc5.mul (hat5Int n (f5Deriv n f a) xi) (hat5Int n (f5Deriv n f a) xi))) (5 ^ n)) (5 ^ n) =
      2 * (5 ^ n : Int) * U3_f5 n f := by
  unfold U3_f5
  rw [← intFinSum_mul_left]
  apply intFinSum_congr (5 ^ n)
  intro a _
  exact f5_u2_eq_galois_l4 n (f5Deriv n f a)

/-- **MAIN M03 THEOREM 1 (EXACT SHARP `F_5^n` `U^3` SHIFT-COUPLING 2D ENERGY THEOREM OVER `Z[ζ_5]`)**:
    `(shiftSpecSum5 n f H phi)^4 <= 16 * (5^n : Int) * (L2_f5 n f)^4 * U3_f5 n f * graphEnergy2D_f5 n H phi`. -/
theorem f5_gowers_u3_shift_coupling_energy (n : Nat) (f : Nat → Int) (H : Nat → Bool) (phi : Nat → Nat)
    (hphi : ∀ h, h < 5 ^ n → phi h < 5 ^ n) :
    let S := shiftSpecSum5 n f H phi
    let L2 := L2_f5 n f
    (S * S) * (S * S) <= 16 * (5 ^ n : Int) * ((L2 * L2) * (L2 * L2)) * U3_f5 n f * graphEnergy2D_f5 n H phi := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  let Hat : Nat → Nat → Cyc5 := fun a xi => hat5Int n (f5Deriv n f a) xi
  let P   : Nat → Nat → Cyc5 := fun a xi => psi5 n H phi a xi
  let Q   : Int := intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Cyc5.mul (Hat a xi) (Cyc5.conj (P a xi)))) (5 ^ n)) (5 ^ n)
  have hstep1 : (2 * M * shiftSpecSum5 n f H phi) * (2 * M * shiftSpecSum5 n f H phi) <=
                (4 * M * (L2_f5 n f * L2_f5 n f)) * Q := by
    have hexp := f5_u3_spectrum_expansion n f H phi
    have hcs := c5_trace_cauchy_schwarz2 Hat (fun a xi => Cyc5.mul (Hat a xi) (Cyc5.conj (P a xi))) (5 ^ n) (5 ^ n)
    dsimp only at hcs
    have hsuu : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Hat a xi)) (5 ^ n)) (5 ^ n) =
                4 * M * (L2_f5 n f * L2_f5 n f) := by
      have hpull : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Hat a xi)) (5 ^ n)) (5 ^ n) =
                   2 * intFinSum (fun a => intFinSum (fun xi => Cyc5.galoisNorm (Hat a xi)) (5 ^ n)) (5 ^ n) := by
        rw [← intFinSum_mul_left]
        apply intFinSum_congr (5 ^ n)
        intro a _
        rw [intFinSum_mul_left]
      rw [hpull, sum_deriv_galoisNorm_eq n f]
      grind
    have hsuv : intFinSum (fun a => intFinSum (fun xi => Cyc5.tr (Cyc5.mul (Hat a xi) (Cyc5.conj (Cyc5.mul (Hat a xi) (Cyc5.conj (P a xi)))))) (5 ^ n)) (5 ^ n) =
                2 * M * shiftSpecSum5 n f H phi := by
      rw [hexp]
      apply intFinSum_congr (5 ^ n)
      intro a _
      apply intFinSum_congr (5 ^ n)
      intro xi _
      congr 1
      rw [Cyc5.conj_mul, Cyc5.conj_conj, Cyc5.mul_assoc]
    rw [hsuu, hsuv] at hcs
    exact hcs
  have hstep2 : Q * Q <= (4 * M * U3_f5 n f) * (4 * (M * M) * graphEnergy2D_f5 n H phi) := by
    have hcs := c5_trace_cauchy_schwarz2
      (fun a xi => Cyc5.mul (Hat a xi) (Cyc5.conj (Hat a xi)))
      (fun a xi => Cyc5.mul (P a xi) (Cyc5.conj (P a xi))) (5 ^ n) (5 ^ n)
    dsimp only at hcs
    have hmid : intFinSum (fun a => intFinSum (fun xi =>
                  Cyc5.tr (Cyc5.mul (Cyc5.mul (Hat a xi) (Cyc5.conj (Hat a xi)))
                                    (Cyc5.conj (Cyc5.mul (P a xi) (Cyc5.conj (P a xi)))))) (5 ^ n)) (5 ^ n) = Q := by
      unfold Q
      apply intFinSum_congr (5 ^ n)
      intro a _
      apply intFinSum_congr (5 ^ n)
      intro xi _
      rw [← Cyc5.tr_mul_conj_eq_2gnorm]
      congr 1
      rw [Cyc5.conj_mul, Cyc5.conj_mul, Cyc5.conj_conj,
          Cyc5.mul_assoc (Hat a xi), ← Cyc5.mul_assoc (Cyc5.conj (Hat a xi)),
          Cyc5.mul_comm (Cyc5.conj (Hat a xi)) (Cyc5.conj (P a xi)),
          Cyc5.mul_assoc (Cyc5.conj (P a xi)), ← Cyc5.mul_assoc (Hat a xi)]
    have hsuu : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Cyc5.mul (Hat a xi) (Cyc5.conj (Hat a xi)))) (5 ^ n)) (5 ^ n) =
                4 * M * U3_f5 n f := by
      have hpull : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Cyc5.mul (Hat a xi) (Cyc5.conj (Hat a xi)))) (5 ^ n)) (5 ^ n) =
                   2 * intFinSum (fun a => intFinSum (fun xi => Cyc5.galoisNorm (Cyc5.mul (Hat a xi) (Hat a xi))) (5 ^ n)) (5 ^ n) := by
        rw [← intFinSum_mul_left]
        apply intFinSum_congr (5 ^ n)
        intro a _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr (5 ^ n)
        intro xi _
        rw [Cyc5.galoisNorm_mul_conj_eq_sq]
      rw [hpull, sum_deriv_galoisNorm_l4_eq n f]
      grind
    have hsvv : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Cyc5.mul (P a xi) (Cyc5.conj (P a xi)))) (5 ^ n)) (5 ^ n) =
                4 * (M * M) * graphEnergy2D_f5 n H phi := by
      have hpull : intFinSum (fun a => intFinSum (fun xi => 2 * Cyc5.galoisNorm (Cyc5.mul (P a xi) (Cyc5.conj (P a xi)))) (5 ^ n)) (5 ^ n) =
                   2 * intFinSum (fun a => intFinSum (fun xi => Cyc5.galoisNorm (Cyc5.mul (P a xi) (P a xi))) (5 ^ n)) (5 ^ n) := by
        rw [← intFinSum_mul_left]
        apply intFinSum_congr (5 ^ n)
        intro a _
        rw [← intFinSum_mul_left]
        apply intFinSum_congr (5 ^ n)
        intro xi _
        rw [Cyc5.galoisNorm_mul_conj_eq_sq]
      rw [hpull, f5_psi_l4_eq_graphEnergy2D n H phi hphi]
      grind
    rw [hmid, hsuu, hsvv] at hcs
    exact hcs
  have hnn1 : 0 <= (2 * M * shiftSpecSum5 n f H phi) * (2 * M * shiftSpecSum5 n f H phi) := Cyc5.int_sq_nonneg _
  have hsq1 := Int.mul_le_mul hstep1 hstep1 hnn1 (Int.le_trans hnn1 hstep1)
  have hre_l : ((2 * M * shiftSpecSum5 n f H phi) * (2 * M * shiftSpecSum5 n f H phi)) *
               ((2 * M * shiftSpecSum5 n f H phi) * (2 * M * shiftSpecSum5 n f H phi)) =
               (16 * ((M * M) * (M * M))) *
               ((shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi) * (shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi)) := by grind
  have hre_r : ((4 * M * (L2_f5 n f * L2_f5 n f)) * Q) * ((4 * M * (L2_f5 n f * L2_f5 n f)) * Q) =
               (16 * (M * M) * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f))) * (Q * Q) := by grind
  rw [hre_l, hre_r] at hsq1
  have hpref_nn : 0 <= 16 * (M * M) * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Cyc5.int_sq_nonneg M)) (Cyc5.int_sq_nonneg _)
  have hchain := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left hstep2 hpref_nn)
  have hre_fin :
      (16 * (M * M) * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f))) *
      ((4 * M * U3_f5 n f) * (4 * (M * M) * graphEnergy2D_f5 n H phi)) =
      (16 * ((M * M) * (M * M))) *
      (16 * M * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) * U3_f5 n f * graphEnergy2D_f5 n H phi) := by grind
  rw [hre_fin] at hchain
  have h16M4 : 0 < 16 * ((M * M) * (M * M)) :=
    Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos hM_pos hM_pos) (Int.mul_pos hM_pos hM_pos))
  by_cases hle :
      (shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi) * (shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi) <=
      16 * M * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) * U3_f5 n f * graphEnergy2D_f5 n H phi
  · exact hle
  · exfalso
    have hm := Int.mul_lt_mul_of_pos_left
      (by omega : 16 * M * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) * U3_f5 n f * graphEnergy2D_f5 n H phi <
                  (shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi) * (shiftSpecSum5 n f H phi * shiftSpecSum5 n f H phi)) h16M4
    omega

/-! ### Part 5: Canonical Argmax Frequency Selector & End-to-End `U^3 => Large 2D Graph Energy` on `F_5^n` -/

def bestFreqBelow5 (n : Nat) (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let b := bestFreqBelow5 n g k
    if Cyc5.galoisNorm (hat5Int n g b) < Cyc5.galoisNorm (hat5Int n g k) then k else b

theorem bestFreqBelow5_spec (n : Nat) (g : Nat → Int) :
    ∀ k, 0 < k → bestFreqBelow5 n g k < k ∧
      ∀ gam, gam < k → Cyc5.galoisNorm (hat5Int n g gam) <= Cyc5.galoisNorm (hat5Int n g (bestFreqBelow5 n g k))
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ =>
    ⟨by simp [bestFreqBelow5], fun gam hg => by
      have hg0 : gam = 0 := by omega
      subst hg0
      simp [bestFreqBelow5]⟩
  | k + 2, _ => by
    have ih := bestFreqBelow5_spec n g (k + 1) (Nat.succ_pos k)
    have hdef : bestFreqBelow5 n g (k + 2) =
        if Cyc5.galoisNorm (hat5Int n g (bestFreqBelow5 n g (k + 1))) < Cyc5.galoisNorm (hat5Int n g (k + 1))
        then k + 1 else bestFreqBelow5 n g (k + 1) := rfl
    rw [hdef]
    by_cases hlt : Cyc5.galoisNorm (hat5Int n g (bestFreqBelow5 n g (k + 1))) < Cyc5.galoisNorm (hat5Int n g (k + 1))
    · simp only [hlt, ite_true]
      refine ⟨Nat.lt_succ_self (k + 1), ?_⟩
      intro gam hg
      by_cases heq : gam = k + 1
      · subst heq
        exact Int.le_refl _
      · exact Int.le_trans (ih.2 gam (by omega)) (Int.le_of_lt hlt)
    · simp only [hlt, ite_false]
      refine ⟨Nat.lt_succ_of_lt ih.1, ?_⟩
      intro gam hg
      by_cases heq : gam = k + 1
      · subst heq
        omega
      · exact ih.2 gam (by omega)

def phiStar5 (n : Nat) (f : Nat → Int) (h : Nat) : Nat :=
  bestFreqBelow5 n (f5Deriv n f h) (5 ^ n)

/-- **MAIN M03 THEOREM 2 (END-TO-END `F_5^n` `U^3 => LARGE 2D DERIVATIVE-GRAPH ADDITIVE ENERGY`)**:
    For EVERY `n : Nat` and EVERY bounded signed `f : Nat → Int` (`∀ x < 5^n, f x * f x <= B`, `0 <= B`):
      `(U3_f5 n f)^3 <= 16 * (5^n : Int)^5 * B^8 * (L2_f5 n f)^4 * graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f)`. -/
theorem f5_gowers_u3_implies_large_graph_energy (n : Nat) (f : Nat → Int) (B : Int)
    (hB : 0 <= B) (hbnd : ∀ x, x < 5 ^ n → f x * f x <= B) :
    let U3 := U3_f5 n f
    let L2 := L2_f5 n f
    let M : Int := (5 ^ n : Int)
    let M5 := (M * M) * (M * M) * M
    let B4 := (B * B) * (B * B)
    let B8 := B4 * B4
    U3 * U3 * U3 <= 16 * M5 * B8 * ((L2 * L2) * (L2 * L2)) * graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f) := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  let S := shiftSpecSum5 n f (fun _ => true) (phiStar5 n f)
  have hU3_le : U3_f5 n f <= (M * (B * B)) * S := by
    have h2M_pos : 0 < 2 * M := by omega
    have hscaled : 2 * M * U3_f5 n f <= 2 * M * ((M * (B * B)) * S) := by
      rw [← sum_deriv_galoisNorm_l4_eq n f]
      unfold S shiftSpecSum5
      rw [← intFinSum_mul_left (M * (B * B)), ← intFinSum_mul_left (2 * M)]
      apply intFinSum_mono (5 ^ n)
      intro h _
      let g := f5Deriv n f h
      let maxH := Cyc5.galoisNorm (hat5Int n g (phiStar5 n f h))
      have hspec := bestFreqBelow5_spec n g (5 ^ n) (Nat.pow_pos (by decide : 0 < 5))
      have h1 : intFinSum (fun xi => Cyc5.galoisNorm (Cyc5.mul (hat5Int n g xi) (hat5Int n g xi))) (5 ^ n) <=
                maxH * intFinSum (fun xi => Cyc5.galoisNorm (hat5Int n g xi)) (5 ^ n) := by
        rw [← intFinSum_mul_left]
        apply intFinSum_mono (5 ^ n)
        intro xi hxi
        exact Int.le_trans (Cyc5.galoisNorm_mul_self_le _)
          (Int.mul_le_mul_of_nonneg_right (hspec.2 xi hxi) (Cyc5.galoisNorm_nonneg _))
      rw [f5_parseval_galoisNorm n g] at h1
      have hL2g : L2_f5 n g <= M * (B * B) := by
        unfold L2_f5 g f5Deriv
        have h1sum : M * (B * B) = intFinSum (fun _ => B * B) (5 ^ n) := by
          have hk : ∀ k, intFinSum (fun _ => B * B) k = (k : Int) * (B * B) := by
            intro k
            induction k with
            | zero => simp [intFinSum]
            | succ r ihr =>
              simp [intFinSum, ihr]
              grind
          exact (hk (5 ^ n)).symm
        rw [h1sum]
        apply intFinSum_mono (5 ^ n)
        intro x hx
        have hre : (f x * f (f5Add n x h)) * (f x * f (f5Add n x h)) =
                   (f x * f x) * (f (f5Add n x h) * f (f5Add n x h)) := by grind
        rw [hre]
        exact Int.mul_le_mul (hbnd x hx) (hbnd (f5Add n x h) (f5Add_lt n x h)) (Cyc5.int_sq_nonneg _) hB
      have h2 := Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_left hL2g (Int.le_of_lt h2M_pos))
        (Cyc5.galoisNorm_nonneg (hat5Int n g (phiStar5 n f h)))
      have hre2 : maxH * (2 * M * (M * (B * B))) = 2 * M * (M * (B * B) * (indInt true * maxH)) := by
        simp [indInt]
        grind
      rw [hre2] at h2
      exact Int.le_trans h1 h2
    by_cases hle : U3_f5 n f <= (M * (B * B)) * S
    · exact hle
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left (by omega : (M * (B * B)) * S < U3_f5 n f) h2M_pos
      omega
  have hU3_nn : 0 <= U3_f5 n f :=
    intFinSum_nonneg (5 ^ n) (fun h _ => intFinSum_nonneg (5 ^ n) (fun h2 _ => Cyc5.int_sq_nonneg _))
  by_cases hU3_0 : U3_f5 n f = 0
  · rw [hU3_0]
    simp
    have hE_nn : 0 <= graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f) :=
      intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ =>
        intFinSum_nonneg (5 ^ n) (fun _ _ => intFinSum_nonneg (5 ^ n) (fun _ _ => by split <;> omega))))
    have h1 : 0 <= 16 * ((M * M) * (M * M) * M) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (Cyc5.int_sq_nonneg M) (Cyc5.int_sq_nonneg M)) (Int.le_of_lt hM_pos))
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 (Cyc5.int_sq_nonneg _)) (Cyc5.int_sq_nonneg _)) hE_nn
  · have hU3_pos : 0 < U3_f5 n f := by omega
    have hphi_lt : ∀ h, h < 5 ^ n → phiStar5 n f h < 5 ^ n :=
      fun h _ => (bestFreqBelow5_spec n (f5Deriv n f h) (5 ^ n) (Nat.pow_pos (by decide : 0 < 5))).1
    have hcoup := f5_gowers_u3_shift_coupling_energy n f (fun _ => true) (phiStar5 n f) hphi_lt
    have hsq2 := Int.mul_le_mul hU3_le hU3_le hU3_nn (Int.le_trans hU3_nn hU3_le)
    have hsq4 := Int.mul_le_mul hsq2 hsq2 (Cyc5.int_sq_nonneg _) (Int.le_trans (Cyc5.int_sq_nonneg _) hsq2)
    have hre_r : (((M * (B * B)) * S) * ((M * (B * B)) * S)) * (((M * (B * B)) * S) * ((M * (B * B)) * S)) =
                 (((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B)))) * ((S * S) * (S * S)) := by grind
    rw [hre_r] at hsq4
    have hpref_nn : 0 <= ((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B))) :=
      Int.mul_nonneg (Cyc5.int_sq_nonneg _) (Cyc5.int_sq_nonneg _)
    have hcomb := Int.le_trans hsq4 (Int.mul_le_mul_of_nonneg_left hcoup hpref_nn)
    have hl_re : (U3_f5 n f * U3_f5 n f) * (U3_f5 n f * U3_f5 n f) = U3_f5 n f * (U3_f5 n f * U3_f5 n f * U3_f5 n f) := by grind
    have hr_re : (((M * M) * (M * M)) * (((B * B) * (B * B)) * ((B * B) * (B * B)))) *
                 (16 * M * ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) * U3_f5 n f *
                  graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f)) =
                 U3_f5 n f * (16 * ((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
                  ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) *
                  graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f)) := by grind
    rw [hl_re, hr_re] at hcomb
    by_cases hfin :
        U3_f5 n f * U3_f5 n f * U3_f5 n f <=
        16 * ((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
        ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) *
        graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f)
    · exact hfin
    · exfalso
      have hm := Int.mul_lt_mul_of_pos_left
        (by omega : 16 * ((M * M) * (M * M) * M) * (((B * B) * (B * B)) * ((B * B) * (B * B))) *
                    ((L2_f5 n f * L2_f5 n f) * (L2_f5 n f * L2_f5 n f)) *
                    graphEnergy2D_f5 n (fun _ => true) (phiStar5 n f) < U3_f5 n f * U3_f5 n f * U3_f5 n f) hU3_pos
      omega

/-! ### Part 6: Audit Supplement — Exact Sharpness & General-Dimension Non-Vacuity -/

private theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

private theorem intFinSum_indicator_one (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then (1 : Int) else 0) M = 1
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then (1 : Int) else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then (1 : Int) else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator_one x0 M (by omega)]

private theorem f5Dot_zero_left : ∀ n x, f5Dot n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Dot, Nat.zero_mod, Nat.zero_mul, Nat.zero_div, Nat.zero_add]
    rw [f5Dot_zero_left n (x / 5)]

private theorem hat5Int_const_one_zero (n : Nat) :
    hat5Int n (fun _ => 1) 0 = Cyc5.ofInt (5 ^ n : Int) := by
  unfold hat5Int hat5
  have h1 : ∀ x, x < 5 ^ n → Cyc5.mul (Cyc5.ofInt 1) (chi5 n 0 x) = Cyc5.ofInt 1 := by
    intro x _
    unfold chi5
    rw [f5Dot_zero_left]
    simp [Cyc5.zetaPow, Cyc5.one, Cyc5.ofInt, Cyc5.mul]
  rw [c5FinSum_congr (5 ^ n) h1]
  have hsum : ∀ k, c5FinSum (fun _ => Cyc5.ofInt 1) k = Cyc5.ofInt (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ihr =>
      simp only [c5FinSum]
      rw [ihr]
      simp [Cyc5.ofInt, Cyc5.add]
  have := hsum (5 ^ n)
  simpa using this

private theorem f5Add_eq_iff_sub (n a b c d : Nat) (hc : c < 5 ^ n) (hd : d < 5 ^ n) :
    f5Add n a b = f5Add n c d ↔ d = f5Sub n (f5Add n a b) c := by
  have _ := hc
  constructor
  · intro heq
    have h1 := f5Add_sub_cancel n (f5Add n a b) c (f5Add_lt n a b)
    rw [heq] at h1
    have hsub := congrArg (fun z => f5Add n z (f5Neg n c)) h1
    have hl : f5Add n (f5Add n c (f5Sub n (f5Add n c d) c)) (f5Neg n c) = f5Sub n (f5Add n c d) c := by
      rw [f5Add_comm n c, f5Add_assoc, f5Add_neg_self,
          f5Add_zero_right n (f5Sub n (f5Add n c d) c) (f5Add_lt n _ _)]
    have hr : f5Add n (f5Add n c d) (f5Neg n c) = d := by
      rw [f5Add_comm n c d, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n d hd]
    rw [hl, hr] at hsub
    rw [← heq] at hsub
    exact hsub.symm
  · intro hd_eq
    rw [hd_eq, f5Add_sub_cancel n (f5Add n a b) c (f5Add_lt n a b)]

/-- Exact sharpness of `f5_gowers_u3_shift_coupling_energy` for every dimension `n : Nat`:
    at `f ≡ 1`, `H ≡ true`, `phi ≡ 0`, the constant `16` and all exponents attain equality
    `S^4 = 16 * (5^n) * L2^4 * U3 * graphEnergy2D = 16 * (5^n)^12`. -/
theorem f5_gowers_u3_shift_coupling_sharp_const_one (n : Nat) :
    let f : Nat → Int := fun _ => 1
    let H : Nat → Bool := fun _ => true
    let phi : Nat → Nat := fun _ => 0
    let S := shiftSpecSum5 n f H phi
    let L2 := L2_f5 n f
    (∀ h, h < 5 ^ n → phi h < 5 ^ n) ∧
    (S * S) * (S * S) =
      16 * (5 ^ n : Int) * ((L2 * L2) * (L2 * L2)) * U3_f5 n f * graphEnergy2D_f5 n H phi := by
  dsimp only
  let M : Int := (5 ^ n : Int)
  refine ⟨fun _ _ => Nat.pow_pos (by decide : 0 < 5), ?_⟩
  have hL2 : L2_f5 n (fun _ => 1) = M := by
    unfold L2_f5
    rw [intFinSum_const]
    simp [M]
  have hDeriv : ∀ h, f5Deriv n (fun _ => 1) h = fun _ => 1 := by
    intro h
    funext x
    simp [f5Deriv]
  have hCorr : ∀ h, f5Corr n (fun _ => 1) h = M := by
    intro h
    unfold f5Corr
    rw [hDeriv h, intFinSum_const]
    simp [M]
  have hU2 : U2_f5 n (fun _ => 1) = M * (M * M) := by
    unfold U2_f5
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hCorr h]), intFinSum_const]
    simp [M]
  have hU3 : U3_f5 n (fun _ => 1) = M * (M * (M * M)) := by
    unfold U3_f5
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hDeriv h, hU2]), intFinSum_const]
    simp [M]
  have hS : shiftSpecSum5 n (fun _ => 1) (fun _ => true) (fun _ => 0) = 2 * M * (M * M) := by
    unfold shiftSpecSum5
    have hgn : Cyc5.galoisNorm (Cyc5.ofInt M) = 2 * (M * M) := by
      unfold Cyc5.galoisNorm Cyc5.ofInt Cyc5.mul Cyc5.conj
      dsimp only
      grind
    rw [intFinSum_congr (5 ^ n) (fun h _ => by
      simp only [indInt, ite_true, Int.one_mul, hDeriv h, hat5Int_const_one_zero n]
      exact hgn), intFinSum_const]
    grind
  have hE : graphEnergy2D_f5 n (fun _ => true) (fun _ => 0) = M * (M * M) := by
    unfold graphEnergy2D_f5
    have h4 : ∀ h1 h2 h3, h1 < 5 ^ n → h2 < 5 ^ n → h3 < 5 ^ n →
        intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (f5Add n h1 h2 = f5Add n h3 h4) &&
             decide (f5Add n 0 0 = f5Add n 0 0)
          then (1 : Int) else 0) (5 ^ n) = 1 := by
      intro h1 h2 h3 _ _ hh3
      have hcongr : ∀ h4, h4 < 5 ^ n →
          (if true && true && true && true &&
              decide (f5Add n h1 h2 = f5Add n h3 h4) &&
              decide (f5Add n 0 0 = f5Add n 0 0)
           then (1 : Int) else 0) =
          (if h4 = f5Sub n (f5Add n h1 h2) h3 then (1 : Int) else 0) := by
        intro h4 hh4
        by_cases heq : h4 = f5Sub n (f5Add n h1 h2) h3
        · have ha := (f5Add_eq_iff_sub n h1 h2 h3 h4 hh3 hh4).mpr heq
          have hl : (if true && true && true && true &&
                        decide (f5Add n h1 h2 = f5Add n h3 h4) &&
                        decide (f5Add n 0 0 = f5Add n 0 0)
                     then (1 : Int) else 0) = 1 := by simp [ha]
          have hr : (if h4 = f5Sub n (f5Add n h1 h2) h3 then (1 : Int) else 0) = 1 := by simp [heq]
          rw [hl, hr]
        · have hne : f5Add n h1 h2 ≠ f5Add n h3 h4 :=
            fun ha => heq ((f5Add_eq_iff_sub n h1 h2 h3 h4 hh3 hh4).mp ha)
          simp [heq, hne]
      rw [intFinSum_congr (5 ^ n) hcongr]
      exact intFinSum_indicator_one (f5Sub n (f5Add n h1 h2) h3) (5 ^ n) (f5Add_lt n _ _)
    have h3 : ∀ h1 h2, h1 < 5 ^ n → h2 < 5 ^ n →
        intFinSum (fun h3 => intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (f5Add n h1 h2 = f5Add n h3 h4) &&
             decide (f5Add n 0 0 = f5Add n 0 0)
          then (1 : Int) else 0) (5 ^ n)) (5 ^ n) = M := by
      intro h1 h2 hh1 hh2
      rw [intFinSum_congr (5 ^ n) (fun h3 hh3 => h4 h1 h2 h3 hh1 hh2 hh3), intFinSum_const]
      simp [M]
    have h2 : ∀ h1, h1 < 5 ^ n →
        intFinSum (fun h2 => intFinSum (fun h3 => intFinSum (fun h4 =>
          if true && true && true && true &&
             decide (f5Add n h1 h2 = f5Add n h3 h4) &&
             decide (f5Add n 0 0 = f5Add n 0 0)
          then (1 : Int) else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) = M * M := by
      intro h1 hh1
      rw [intFinSum_congr (5 ^ n) (fun h2 hh2 => h3 h1 h2 hh1 hh2), intFinSum_const]
      simp [M]
    rw [intFinSum_congr (5 ^ n) h2, intFinSum_const]
    simp [M]
  rw [hL2, hU3, hS, hE]
  change ((2 * M * (M * M)) * (2 * M * (M * M))) * ((2 * M * (M * M)) * (2 * M * (M * M))) =
    16 * M * ((M * M) * (M * M)) * (M * (M * (M * M))) * (M * (M * M))
  grind

/-- General-dimension non-vacuity check for `f5_gowers_u3_implies_large_graph_energy`:
    for every `n : Nat`, `f ≡ 1` and `B = 1` jointly satisfy all hypotheses with strictly positive `U3_f5`. -/
theorem nonvacuity_f5_gowers_u3_large_graph_energy (n : Nat) :
    ∃ (f : Nat → Int) (B : Int),
      0 <= B ∧ (∀ x, x < 5 ^ n → f x * f x <= B) ∧ 0 < U3_f5 n f := by
  refine ⟨fun _ => 1, 1, by omega, fun _ _ => by dsimp only; omega, ?_⟩
  let M : Int := (5 ^ n : Int)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 5))
  have hDeriv : ∀ h, f5Deriv n (fun _ => 1) h = fun _ => 1 := by
    intro h
    funext x
    simp [f5Deriv]
  have hCorr : ∀ h, f5Corr n (fun _ => 1) h = M := by
    intro h
    unfold f5Corr
    rw [hDeriv h, intFinSum_const]
    simp [M]
  have hU2 : U2_f5 n (fun _ => 1) = M * (M * M) := by
    unfold U2_f5
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hCorr h]), intFinSum_const]
    simp [M]
  have hU3 : U3_f5 n (fun _ => 1) = M * (M * (M * M)) := by
    unfold U3_f5
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [hDeriv h, hU2]), intFinSum_const]
    simp [M]
  rw [hU3]
  exact Int.mul_pos hM_pos (Int.mul_pos hM_pos (Int.mul_pos hM_pos hM_pos))

end Erdos142.F5GowersU3Coupling
