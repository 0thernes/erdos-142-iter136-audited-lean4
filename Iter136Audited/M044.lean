set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M044 — `F_7^n` Gowers `U^4` Cubic Symmetry Integration & 3D Shift-Coupling Lift

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `F7_Gowers_U4_ShiftCoupling.lean` (Module 44, namespace `Erdos142.F7GowersU4ShiftCoupling`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (19 syntax/tactic/proof errors + 1 mathematically false intermediate theorem)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies the `F_7^n` Gowers `U^4` cubic symmetry integration and fiberwise shift-coupling
step over `Z[ζ_7]`:

1. **Exact `Z[ζ_7]` Cyclotomic Ring & 4th-Power Hölder Inequality (Parts 1–2):**
   Unconditionally proves all 63 algebraic, Galois-norm, finite-sum, 4th-power Hölder
   (`(∑_{i < m} a_i)^4 ≤ m^3 ∑_{i < m} a_i^4`), and base-7 trilinear tensor contraction identities
   from the original extract verbatim.
2. **Defect Found & Formally Refuted in Part 3 (`cubicChi7_conj_deriv2_of_symm`):**
   The raw extract asserted that taking two discrete multiplicative derivatives `derivC7` of
   `u ↦ conj (cubicChi7 n (tensorScale6 T) u)` yields `ζ_7^{3 (T(h1,h1,h2) + T(h1,h2,h2))} * chi7 n (tensorVec7 n T h1 h2) x`.
   This statement is **mathematically FALSE**: because `6 * 6 = 36 ≡ 1 (mod 7)`, applying `conj` on
   top of `tensorScale6` cancels the `6` factor and leaves `ζ_7^{+T(u,u,u)}`, whose second finite
   difference has linear term `6 * T(h1, h2, x) ≡ -T(h1, h2, x) (mod 7)` (since `3! = 6 ≡ -1 (mod 7)`),
   producing **`conj (chi7 n (tensorVec7 n T h1 h2) x)`**, not `chi7 n (tensorVec7 n T h1 h2) x`.
   * Formally refuted at `n = 1`, `T ≡ 1`, `h1 = h2 = x = 1` (`z5 ≠ one`) in
     `defect_cubicChi7_conj_deriv2_of_symm_refuted`.
   * Repaired faithfully in `cubicChi7_conj_deriv2_of_symm_corrected` (exact conjugated character) and
     paired with `cubicChi7_deriv2_of_symm` showing that the un-conjugated `cubicChi7 n (tensorScale6 T)`
     gives the un-conjugated `+chi7 n (tensorVec7 n T h1 h2) x` with phase constant
     `4 * (T(h1,h1,h2) + T(h1,h2,h2))`.
3. **Main Theorem 1 (`f7_symm_tensor_spec_eq_u3_cubic`) — VERIFIED VERBATIM:**
   Despite the sign defect in its raw helper lemma, the headline cubic `U^4` symmetry integration
   identity holds **verbatim** for every symmetric 3-tensor `T` on `F_7^n` and every `f : Nat → Int`,
   because `f` is `Int`-valued and `Cyc7.galoisNorm` is invariant under both `zetaPow` multiplication
   and `Cyc7.conj`. We also prove the un-conjugated companion `f7_symm_tensor_spec_eq_u3_cubic_unconj`.
4. **Main Theorem 2 (`f7_u4_to_3d_deriv_graph_energy`) — VERIFIED VERBATIM + Constructive Lift & Non-Vacuity Audit:**
   Verifies the original conditional `U^3`-to-`U^4` 4th-power Hölder lift verbatim, and adds:
   * `f7_u4_to_3d_deriv_graph_energy_of_selector`: the constructive fixed-selector lift for any
     explicit `psi : Nat → Nat → Nat` (usable with an actual Fourier argmax frequency selector).
   * `derivGraphEnergy7_const_zero`, `u3_f7_le_L2_pow4`, `nonvacuity_f7_u4_to_3d_deriv_graph_energy_hfiber`,
     and `nonvacuity_f7_u4_to_3d_deriv_graph_energy`: prove for every `n : Nat` that all hypotheses of
     `f7_u4_to_3d_deriv_graph_energy` are jointly satisfiable, while transparently documenting a
     structural existential-witness weakness in the original Part 4 statement: because neither `hfiber`
     nor the existential conclusion links `phi`/`psi` to `hat7Int`, both existential inequalities are
     already satisfied unconditionally by the maximal-energy constant map `phi ≡ 0` / `psi ≡ 0`
     (`derivGraphEnergy7 n (fun _ => 0) = (7 ^ n)^3`) without invoking Fourier analysis.

This module does **not** prove the `F_7^n` Gowers `U^4` inverse theorem, Balog–Szemerédi–Gowers /
Freiman–Ruzsa / bilinear Bogolyubov steps, or any asymptotic bound for `r_k(N)`.
-/

namespace Erdos142.F7GowersU4ShiftCoupling

/-! ### Part 1: Exact `Z[ζ_7]` Ring, 21-Square Norm & Exact 4th-Power Sum Inequality -/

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

def galoisNorm (u : Cyc7) : Int :=
  let p := mul u (conj u)
  3 * p.a0 - p.a2 - p.a3

theorem add_zero (u : Cyc7) : add u zero = u := by
  cases u; simp [add, zero]

theorem zero_add (u : Cyc7) : add zero u = u := by
  cases u; simp [add, zero]

theorem mul_zero (u : Cyc7) : mul u zero = zero := by
  cases u; simp [mul, zero]

theorem zero_mul (u : Cyc7) : mul zero u = zero := by
  cases u; simp [mul, zero]

theorem mul_one (u : Cyc7) : mul u one = u := by
  cases u; simp [mul, one]

theorem one_mul (u : Cyc7) : mul one u = u := by
  cases u; simp [mul, one]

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
    rw [conj_mul, conj_mul, conj_conj]
    calc mul (mul u (conj u)) (mul (conj u) u)
        = mul u (mul (conj u) (mul (conj u) u)) := mul_assoc _ _ _
      _ = mul u (mul (mul (conj u) u) (conj u)) := by rw [mul_comm (conj u) (mul (conj u) u)]
      _ = mul u (mul (mul u (conj u)) (conj u)) := by rw [mul_comm (conj u) u]
      _ = mul u (mul u (mul (conj u) (conj u))) := by rw [mul_assoc u (conj u) (conj u)]
      _ = mul (mul u u) (mul (conj u) (conj u)) := (mul_assoc _ _ _).symm
  rw [h1]

theorem galoisNorm_mul_self_le (u : Cyc7) : galoisNorm (mul u u) <= galoisNorm u * galoisNorm u := by
  have h1 : galoisNorm u * galoisNorm u - galoisNorm (mul u u) = 2 * galoisNorm (mul u (galois2 u)) := by
    cases u; unfold galoisNorm mul conj galois2; dsimp only; grind
  have h2 := galoisNorm_nonneg (mul u (galois2 u))
  omega

theorem galoisNorm_lincomb (a b : Int) (u v : Cyc7) :
    galoisNorm (add (smul a u) (smul b v)) =
      (a * a) * galoisNorm u + (a * b) * tr (mul u (conj v)) + (b * b) * galoisNorm v := by
  cases u; cases v; unfold galoisNorm tr add smul mul conj; dsimp only; grind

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

theorem galoisNorm_mul_zetaPow (r : Nat) (u : Cyc7) : galoisNorm (mul (zetaPow r) u) = galoisNorm u := by
  unfold galoisNorm
  have h1 : mul (mul (zetaPow r) u) (conj (mul (zetaPow r) u)) = mul u (conj u) := by
    rw [conj_mul, mul_assoc, mul_comm u, mul_assoc, ← mul_assoc (zetaPow r) (conj (zetaPow r)),
        zetaPow_mul_conj, one_mul, mul_comm (conj u)]
  rw [h1]

end Cyc7

/-! ### Part 2: Finite Sums, Base-7 Vector Space & Symmetric 3-Tensor Calculus -/

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => Cyc7.zero
  | k + 1 => Cyc7.add (c7FinSum f k) (f k)

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => (0 : Nat)) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum]; rw [natFinSum_add f g k]; omega

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum]; rw [natFinSum_mul_left c f k, Nat.mul_add]

theorem natFinSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i * c) k = natFinSum f k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum]; rw [natFinSum_mul_right c f k, Nat.add_mul]

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_mod7_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i % 7 = g i % 7) → natFinSum f k % 7 = natFinSum g k % 7
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [Nat.add_mod, natFinSum_mod7_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h k (Nat.lt_succ_self k), ← Nat.add_mod]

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
            = intFinSum (fun _ => (0 : Int)) M :=
              intFinSum_congr M (fun i hi => by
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

theorem int_sum_sq_le_mul_sum_sq (a : Nat → Int) (m : Nat) :
    (intFinSum a m) * (intFinSum a m) <= (m : Int) * intFinSum (fun i => a i * a i) m := by
  induction m with
  | zero => simp [intFinSum]
  | succ q ihq =>
    simp only [intFinSum]
    let S := intFinSum a q
    let Q := intFinSum (fun i => a i * a i) q
    change S * S <= (q : Int) * Q at ihq
    change (S + a q) * (S + a q) <= ((q + 1 : Nat) : Int) * (Q + a q * a q)
    have hnn := intFinSum_nonneg q (fun i _ => Cyc7.int_sq_nonneg (a i - a q))
    have hexp : intFinSum (fun i => (a i - a q) * (a i - a q)) q =
        Q - 2 * a q * S + (q : Int) * (a q * a q) := by
      rw [intFinSum_congr q (fun i _ => by grind : ∀ i, i < q →
            (a i - a q) * (a i - a q) = a i * a i + (-(2 * a q)) * a i + a q * a q),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_const]
      grind
    have hre : ((q + 1 : Nat) : Int) * (Q + a q * a q) - (S + a q) * (S + a q) =
               ((q : Int) * Q - S * S) + (Q - 2 * a q * S + (q : Int) * (a q * a q)) := by grind
    omega

/-- Exact 4th-power Hölder / double Cauchy-Schwarz inequality: `(∑_{i < m} a_i)^4 <= m^3 * ∑_{i < m} a_i^4`! -/
theorem int_sum_pow4_le (a : Nat → Int) (m : Nat) :
    (intFinSum a m) ^ 4 <= (m : Int) ^ 3 * intFinSum (fun i => (a i) ^ 4) m := by
  have h1 := int_sum_sq_le_mul_sum_sq a m
  have h2 := int_sum_sq_le_mul_sum_sq (fun i => a i * a i) m
  have hsq := int_sq_le_sq (Cyc7.int_sq_nonneg (intFinSum a m)) h1
  have hm2 : (0 : Int) <= (m : Int) * (m : Int) := Cyc7.int_sq_nonneg (m : Int)
  have hcomb := Int.le_trans hsq (by
    have hre : ((m : Int) * intFinSum (fun i => a i * a i) m) * ((m : Int) * intFinSum (fun i => a i * a i) m) =
               ((m : Int) * (m : Int)) * (intFinSum (fun i => a i * a i) m * intFinSum (fun i => a i * a i) m) := by grind
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left h2 hm2)
  have hpow4 : (intFinSum a m) ^ 4 = (intFinSum a m * intFinSum a m) * (intFinSum a m * intFinSum a m) := by grind
  have hcon : intFinSum (fun i => (a i * a i) * (a i * a i)) m = intFinSum (fun i => (a i) ^ 4) m :=
    intFinSum_congr m (fun i _ => by grind)
  rw [hcon] at hcomb
  have hr : ((m : Int) * (m : Int)) * ((m : Int) * intFinSum (fun i => (a i) ^ 4) m) =
            (m : Int) ^ 3 * intFinSum (fun i => (a i) ^ 4) m := by grind
  rw [hpow4, ← hr]
  exact hcomb

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => Cyc7.mul c (f i)) k = Cyc7.mul c (c7FinSum f k)
  | 0 => by simp [c7FinSum, Cyc7.mul_zero]
  | k + 1 => by simp only [c7FinSum]; rw [c7FinSum_mul_left c f k, Cyc7.mul_add]

theorem c7FinSum_conj (f : Nat → Cyc7) :
    ∀ k, Cyc7.conj (c7FinSum f k) = c7FinSum (fun i => Cyc7.conj (f i)) k
  | 0 => by simp [c7FinSum, Cyc7.conj, Cyc7.zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [Cyc7.conj_add, c7FinSum_conj f k]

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
    have := f7Add_lt n (x / 7) (y / 7)
    omega

theorem f7Add_comm : ∀ n x y, f7Add n x y = f7Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f7Add]
    rw [Nat.add_comm (x % 7) (y % 7), f7Add_comm n (x / 7) (y / 7)]

theorem getDigit7_f7Add :
    ∀ n x y i, i < n → getDigit7 (f7Add n x y) i = (getDigit7 x i + getDigit7 y i) % 7
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, y, 0, _ => by
    simp only [getDigit7, Nat.pow_zero, Nat.div_one, f7Add]
    have hm : ((x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)) % 7 = (x % 7 + y % 7) % 7 := by omega
    exact hm
  | n + 1, x, y, i + 1, hi => by
    have ih := getDigit7_f7Add n (x / 7) (y / 7) i (by omega)
    have hshift : ∀ z, getDigit7 z (i + 1) = getDigit7 (z / 7) i := fun z => by
      unfold getDigit7; rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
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
        have hstepL : natFinSum (fun i => getDigit7 a i * getDigit7 x i) (r + 1 + 1) =
            natFinSum (fun i => getDigit7 a i * getDigit7 x i) (r + 1) +
              getDigit7 a (r + 1) * getDigit7 x (r + 1) := rfl
        have hstepR : natFinSum (fun i => getDigit7 (a / 7) i * getDigit7 (x / 7) i) (r + 1) =
            natFinSum (fun i => getDigit7 (a / 7) i * getDigit7 (x / 7) i) r +
              getDigit7 (a / 7) r * getDigit7 (x / 7) r := rfl
        rw [hstepL, ihr, hstepR]
        have hga : getDigit7 a (r + 1) = getDigit7 (a / 7) r := by
          unfold getDigit7; rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        have hgx : getDigit7 x (r + 1) = getDigit7 (x / 7) r := by
          unfold getDigit7; rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hga, hgx]
        omega
    rw [hshift n, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

def trilin7 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z : Nat) : Nat :=
  natFinSum (fun i => natFinSum (fun j => natFinSum (fun k =>
    T i j k * getDigit7 x i * getDigit7 y j * getDigit7 z k) n) n) n % 7

def tensorScale6 (T : Nat → Nat → Nat → Nat) (i j k : Nat) : Nat := (6 * T i j k) % 7
def cubicChi7 (n : Nat) (T : Nat → Nat → Nat → Nat) (x : Nat) : Cyc7 := Cyc7.zetaPow (trilin7 n T x x x)

/-- Contraction vector `v = T(h1, h2, ·) ∈ F_7^n` whose `k`-th digit is `∑_{i,j<n} T_{ijk} h1_i h2_j mod 7`. -/
def tensorCoord7 (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 k : Nat) : Nat :=
  natFinSum (fun i => natFinSum (fun j => T i j k * getDigit7 h1 i * getDigit7 h2 j) n) n % 7

def tensorVec7Aux (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tensorVec7Aux n T h1 h2 k + tensorCoord7 n T h1 h2 k * 7 ^ k

def tensorVec7 (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 : Nat) : Nat := tensorVec7Aux n T h1 h2 n

theorem tensorVec7Aux_lt (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 : Nat) :
    ∀ k, tensorVec7Aux n T h1 h2 k < 7 ^ k
  | 0 => by simp [tensorVec7Aux]
  | k + 1 => by
    simp only [tensorVec7Aux, Nat.pow_succ]
    have hlt := tensorVec7Aux_lt n T h1 h2 k
    have hc : tensorCoord7 n T h1 h2 k < 7 := Nat.mod_lt _ (by omega)
    have hmul : tensorCoord7 n T h1 h2 k * 7 ^ k <= 6 * 7 ^ k := Nat.mul_le_mul_right (7 ^ k) (by omega)
    omega

theorem getDigit7_tensorVec7Aux (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 : Nat) :
    ∀ k i, i < k → getDigit7 (tensorVec7Aux n T h1 h2 k) i = tensorCoord7 n T h1 h2 i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    simp only [tensorVec7Aux]
    by_cases heq : i = k
    · subst heq
      unfold getDigit7
      have hlt := tensorVec7Aux_lt n T h1 h2 i
      have hdiv : (tensorVec7Aux n T h1 h2 i + tensorCoord7 n T h1 h2 i * 7 ^ i) / 7 ^ i =
                  tensorCoord7 n T h1 h2 i := by
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hc : tensorCoord7 n T h1 h2 i < 7 := Nat.mod_lt _ (by omega)
      rw [hdiv, Nat.mod_eq_of_lt hc]
    · have ih := getDigit7_tensorVec7Aux n T h1 h2 k i (by omega)
      unfold getDigit7 at ih ⊢
      have hsplit : 7 ^ k = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by
        have he : k = (k - 1 - i) + 1 + i := by omega
        calc 7 ^ k
            = 7 ^ ((k - 1 - i) + 1 + i) := by rw [← he]
          _ = 7 ^ (k - 1 - i) * 7 ^ 1 * 7 ^ i := by rw [Nat.pow_add, Nat.pow_add]
          _ = 7 * 7 ^ (k - 1 - i) * 7 ^ i := by rw [Nat.pow_one]; grind
      have hdiv : (tensorVec7Aux n T h1 h2 k + tensorCoord7 n T h1 h2 k * 7 ^ k) / 7 ^ i =
                  tensorVec7Aux n T h1 h2 k / 7 ^ i + 7 * (tensorCoord7 n T h1 h2 k * 7 ^ (k - 1 - i)) := by
        have hm : tensorCoord7 n T h1 h2 k * 7 ^ k = (7 * (tensorCoord7 n T h1 h2 k * 7 ^ (k - 1 - i))) * 7 ^ i := by
          rw [hsplit]; grind
        rw [hm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih

theorem f7Dot_tensorVec7_eq_trilin7 (n : Nat) (T : Nat → Nat → Nat → Nat) (h1 h2 x : Nat) :
    f7Dot n (tensorVec7 n T h1 h2) x = trilin7 n T h1 h2 x := by
  rw [f7Dot_eq_natFinSum]
  unfold trilin7 tensorVec7
  have h1 : natFinSum (fun k => getDigit7 (tensorVec7Aux n T h1 h2 n) k * getDigit7 x k) n % 7 =
            natFinSum (fun k => natFinSum (fun i => natFinSum (fun j =>
              T i j k * getDigit7 h1 i * getDigit7 h2 j * getDigit7 x k) n) n) n % 7 := by
    apply natFinSum_mod7_congr n
    intro k hk
    rw [getDigit7_tensorVec7Aux n T h1 h2 n k hk]
    unfold tensorCoord7
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natFinSum_mul_right]
    congr 1
    apply natFinSum_congr n
    intro i _
    rw [← natFinSum_mul_right]
  rw [h1]
  congr 1
  rw [natFinSum_swap]
  apply natFinSum_congr n
  intro i _
  rw [natFinSum_swap]

theorem trilin7_add_1 (n : Nat) (T : Nat → Nat → Nat → Nat) (x1 x2 y z : Nat) :
    trilin7 n T (f7Add n x1 x2) y z = (trilin7 n T x1 y z + trilin7 n T x2 y z) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n; intro i hi; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro j _; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro k _; rw [getDigit7_f7Add n x1 x2 i hi]
  rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), Nat.mod_mod,
      ← Nat.mul_mod (T i j k), ← Nat.mul_mod (T i j k * _), ← Nat.mul_mod]
  congr 1; grind

theorem trilin7_add_2 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y1 y2 z : Nat) :
    trilin7 n T x (f7Add n y1 y2) z = (trilin7 n T x y1 z + trilin7 n T x y2 z) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n; intro i _; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro j hj; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro k _; rw [getDigit7_f7Add n y1 y2 j hj]
  rw [Nat.mul_mod, Nat.mul_mod (T i j k * getDigit7 x i), Nat.mod_mod,
      ← Nat.mul_mod (T i j k * getDigit7 x i), ← Nat.mul_mod]
  congr 1; grind

theorem trilin7_add_3 (n : Nat) (T : Nat → Nat → Nat → Nat) (x y z1 z2 : Nat) :
    trilin7 n T x y (f7Add n z1 z2) = (trilin7 n T x y z1 + trilin7 n T x y z2) % 7 := by
  unfold trilin7
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← natFinSum_add]
  apply natFinSum_mod7_congr n; intro i _; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro j _; rw [← natFinSum_add]
  apply natFinSum_mod7_congr n; intro k hk; rw [getDigit7_f7Add n z1 z2 k hk]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  congr 1; grind

def f7Deriv (n : Nat) (f : Nat → Int) (h x : Nat) : Int := f x * f (f7Add n x h)
def L2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (7 ^ n)
def U1_f7 (n : Nat) (f : Nat → Int) : Int := let s := intFinSum f (7 ^ n); s * s
def U2_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U1_f7 n (f7Deriv n f h)) (7 ^ n)
def U3_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U2_f7 n (f7Deriv n f h)) (7 ^ n)
def U4_f7 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun h => U3_f7 n (f7Deriv n f h)) (7 ^ n)

def hat7Int (n : Nat) (f : Nat → Int) (gam : Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (chi7 n gam x)) (7 ^ n)

def derivC7 (n : Nat) (g : Nat → Cyc7) (h x : Nat) : Cyc7 :=
  Cyc7.mul (g x) (Cyc7.conj (g (f7Add n x h)))

def corrC7 (n : Nat) (g : Nat → Cyc7) (h : Nat) : Cyc7 :=
  c7FinSum (fun x => derivC7 n g h x) (7 ^ n)

def U2_c7 (n : Nat) (g : Nat → Cyc7) : Int :=
  intFinSum (fun h => Cyc7.galoisNorm (corrC7 n g h)) (7 ^ n)

def U3_c7 (n : Nat) (g : Nat → Cyc7) : Int :=
  intFinSum (fun h => U2_c7 n (derivC7 n g h)) (7 ^ n)

theorem derivC7_mul (n : Nat) (g1 g2 : Nat → Cyc7) (h x : Nat) :
    derivC7 n (fun y => Cyc7.mul (g1 y) (g2 y)) h x =
      Cyc7.mul (derivC7 n g1 h x) (derivC7 n g2 h x) := by
  unfold derivC7
  rw [Cyc7.conj_mul]
  let A := g1 x
  let B := g2 x
  let C := Cyc7.conj (g1 (f7Add n x h))
  let D := Cyc7.conj (g2 (f7Add n x h))
  show Cyc7.mul (Cyc7.mul A B) (Cyc7.mul C D) = Cyc7.mul (Cyc7.mul A C) (Cyc7.mul B D)
  calc Cyc7.mul (Cyc7.mul A B) (Cyc7.mul C D)
      = Cyc7.mul A (Cyc7.mul B (Cyc7.mul C D)) := Cyc7.mul_assoc _ _ _
    _ = Cyc7.mul A (Cyc7.mul (Cyc7.mul B C) D) := by rw [← Cyc7.mul_assoc B C D]
    _ = Cyc7.mul A (Cyc7.mul (Cyc7.mul C B) D) := by rw [Cyc7.mul_comm B C]
    _ = Cyc7.mul A (Cyc7.mul C (Cyc7.mul B D)) := by rw [Cyc7.mul_assoc C B D]
    _ = Cyc7.mul (Cyc7.mul A C) (Cyc7.mul B D) := (Cyc7.mul_assoc _ _ _).symm

/-! ### Part 3: Defect Refutation, Corrected Cubic 2nd Derivative & Exact `U^4` Symmetry Integration -/

/-- **DEFECT REFUTATION (`cubicChi7_conj_deriv2_of_symm`):**
    The original raw draft claimed that `derivC7 n (derivC7 n (fun u => conj (cubicChi7 n (tensorScale6 T) u)) h1) h2 x`
    equals `zetaPow (3 * (T(h1,h1,h2) + T(h1,h2,h2))) * chi7 n (tensorVec7 n T h1 h2) x`.
    This is mathematically FALSE: at `n = 1`, `T ≡ 1` (trivially symmetric), `h1 = 1`, `h2 = 1`, `x = 1`,
    the LHS evaluates to `Cyc7.z5` (`ζ_7^5`) whereas the claimed RHS evaluates to `Cyc7.one` (`1`). -/
theorem defect_cubicChi7_conj_deriv2_of_symm_refuted :
    ¬ (∀ (n : Nat) (T : Nat → Nat → Nat → Nat),
        (∀ i j k, T i j k % 7 = T j i k % 7) →
        (∀ i j k, T i j k % 7 = T i k j % 7) →
        ∀ h1 h2 x : Nat,
          derivC7 n (derivC7 n (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) h1) h2 x =
            Cyc7.mul (Cyc7.zetaPow (3 * (trilin7 n T h1 h1 h2 + trilin7 n T h1 h2 h2)))
                     (chi7 n (tensorVec7 n T h1 h2) x)) := by
  intro hraw
  have hce := hraw 1 (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) 1 1 1
  have hneq :
      derivC7 1 (derivC7 1 (fun u => Cyc7.conj (cubicChi7 1 (tensorScale6 (fun _ _ _ => 1)) u)) 1) 1 1 ≠
        Cyc7.mul
          (Cyc7.zetaPow (3 * (trilin7 1 (fun _ _ _ => 1) 1 1 1 + trilin7 1 (fun _ _ _ => 1) 1 1 1)))
          (chi7 1 (tensorVec7 1 (fun _ _ _ => 1) 1 1) 1) := by
    decide
  exact hneq hce

/-- **CORRECTED 2nd discrete derivative of `u ↦ conj (cubicChi7 n (tensorScale6 T) u)`:**
    For any symmetric 3-tensor `T` over `F_7`, because `conj (ζ_7^{6 T(u,u,u)}) = ζ_7^{T(u,u,u)}` and
    the 2nd finite difference of `T(u,u,u)` has linear term `6 * T(h1,h2,x) ≡ -T(h1,h2,x) (mod 7)`,
    the exact 2nd derivative factors with **`Cyc7.conj (chi7 n (tensorVec7 n T h1 h2) x)`**. -/
theorem cubicChi7_conj_deriv2_of_symm_corrected (n : Nat) (T : Nat → Nat → Nat → Nat)
    (hs12 : ∀ i j k, T i j k % 7 = T j i k % 7)
    (hs23 : ∀ i j k, T i j k % 7 = T i k j % 7) (h1 h2 x : Nat) :
    derivC7 n (derivC7 n (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) h1) h2 x =
      Cyc7.mul (Cyc7.zetaPow (3 * (trilin7 n T h1 h1 h2 + trilin7 n T h1 h2 h2)))
               (Cyc7.conj (chi7 n (tensorVec7 n T h1 h2) x)) := by
  have hbase : ∀ u, Cyc7.conj (cubicChi7 n (tensorScale6 T) u) = Cyc7.zetaPow (trilin7 n T u u u) := by
    intro u
    unfold cubicChi7
    rw [Cyc7.zetaPow_conj, ← Cyc7.zetaPow_mod (6 * trilin7 n (tensorScale6 T) u u u),
        ← Cyc7.zetaPow_mod (trilin7 n T u u u)]
    congr 1
    have hsc6 : trilin7 n (tensorScale6 T) u u u = (6 * trilin7 n T u u u) % 7 := by
      unfold trilin7 tensorScale6
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← natFinSum_mul_left]
      apply natFinSum_mod7_congr n; intro i _; rw [← natFinSum_mul_left]
      apply natFinSum_mod7_congr n; intro j _; rw [← natFinSum_mul_left]
      apply natFinSum_mod7_congr n; intro k _
      rw [Nat.mul_mod, Nat.mul_mod ((6 * T i j k) % 7 * _), Nat.mul_mod ((6 * T i j k) % 7), Nat.mod_mod,
          ← Nat.mul_mod (6 * T i j k), ← Nat.mul_mod (6 * T i j k * _), ← Nat.mul_mod]
      congr 1; grind
    rw [hsc6]
    omega
  have hsw12 : ∀ a b c, trilin7 n T a b c = trilin7 n T b a c := by
    intro a b c
    unfold trilin7
    rw [natFinSum_swap]
    apply natFinSum_mod7_congr n; intro j _
    apply natFinSum_mod7_congr n; intro i _
    apply natFinSum_mod7_congr n; intro k _
    have hs := hs12 i j k
    rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), hs,
        ← Nat.mul_mod (T j i k), ← Nat.mul_mod (T j i k * _), ← Nat.mul_mod]
    congr 1; grind
  have hsw23 : ∀ a b c, trilin7 n T a b c = trilin7 n T a c b := by
    intro a b c
    unfold trilin7
    apply natFinSum_mod7_congr n; intro i _
    rw [natFinSum_swap]
    apply natFinSum_mod7_congr n; intro k _
    apply natFinSum_mod7_congr n; intro j _
    have hs := hs23 i j k
    rw [Nat.mul_mod, Nat.mul_mod (T i j k * _), Nat.mul_mod (T i j k), hs,
        ← Nat.mul_mod (T i k j), ← Nat.mul_mod (T i k j * _), ← Nat.mul_mod]
    congr 1; grind
  have hstep : ∀ (P : Nat → Nat) (h y : Nat),
      derivC7 n (fun u => Cyc7.zetaPow (P u)) h y = Cyc7.zetaPow ((P y + 6 * P (f7Add n y h)) % 7) := by
    intro P h y
    unfold derivC7
    rw [Cyc7.zetaPow_conj, ← Cyc7.zetaPow_add, Cyc7.zetaPow_mod]
  have hfun0 : (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) =
      (fun u => Cyc7.zetaPow (trilin7 n T u u u)) := funext hbase
  rw [hfun0]
  let P0 : Nat → Nat := fun u => trilin7 n T u u u
  let P1 : Nat → Nat := fun u => (P0 u + 6 * P0 (f7Add n u h1)) % 7
  have hd1 : derivC7 n (fun u => Cyc7.zetaPow (P0 u)) h1 = fun u => Cyc7.zetaPow (P1 u) :=
    funext (fun u => hstep P0 h1 u)
  rw [hd1, hstep P1 h2 x]
  unfold chi7
  rw [f7Dot_tensorVec7_eq_trilin7, Cyc7.zetaPow_conj, ← Cyc7.zetaPow_add,
      ← Cyc7.zetaPow_mod (3 * _ + 6 * _)]
  congr 1
  have hexp0 : ∀ u v, P0 (f7Add n u v) =
      (P0 u + 3 * trilin7 n T u u v + 3 * trilin7 n T u v v + P0 v) % 7 := by
    intro u v
    unfold P0
    have h1_sym : trilin7 n T u v u = trilin7 n T u u v := hsw23 u v u
    have h2_sym : trilin7 n T v u u = trilin7 n T u u v := by rw [hsw12 v u u, hsw23 u v u]
    have h3_sym : trilin7 n T v u v = trilin7 n T u v v := hsw12 v u v
    have h4_sym : trilin7 n T v v u = trilin7 n T u v v := by rw [hsw23 v v u, hsw12 v u v]
    rw [trilin7_add_1, trilin7_add_2, trilin7_add_2,
        trilin7_add_3, trilin7_add_3, trilin7_add_3, trilin7_add_3,
        h1_sym, h2_sym, h3_sym, h4_sym]
    omega
  have hP1 : ∀ u, P1 u = (4 * trilin7 n T u u h1 + 4 * trilin7 n T u h1 h1 + 6 * P0 h1) % 7 := by
    intro u; unfold P1; rw [hexp0 u h1]; omega
  rw [hP1 x, hP1 (f7Add n x h2)]
  have hx1 : trilin7 n T x h2 h1 = trilin7 n T h1 h2 x := by
    rw [hsw23 x h2 h1, hsw12 x h1 h2, hsw23 h1 x h2]
  have hx2 : trilin7 n T h2 x h1 = trilin7 n T h1 h2 x := by
    rw [hsw12 h2 x h1, hx1]
  have hh1 : trilin7 n T h2 h1 h1 = trilin7 n T h1 h1 h2 := by
    rw [hsw12 h2 h1 h1, hsw23 h1 h2 h1]
  have hh2 : trilin7 n T h2 h2 h1 = trilin7 n T h1 h2 h2 := by
    rw [hsw23 h2 h2 h1, hsw12 h2 h1 h2]
  rw [trilin7_add_1 n T x h2 (f7Add n x h2) h1,
      trilin7_add_2 n T x x h2 h1, trilin7_add_2 n T h2 x h2 h1,
      trilin7_add_1 n T x h2 h1 h1,
      hx1, hx2, hh1, hh2]
  omega

/-- Companion exact 2nd derivative of the un-conjugated `cubicChi7 n (tensorScale6 T)`:
    `tensorScale6` alone cancels the `3! = 6 ≡ -1 (mod 7)` sign and produces the un-conjugated
    `chi7 n (tensorVec7 n T h1 h2) x` with phase constant `4 * (T(h1,h1,h2) + T(h1,h2,h2))`. -/
theorem cubicChi7_deriv2_of_symm (n : Nat) (T : Nat → Nat → Nat → Nat)
    (hs12 : ∀ i j k, T i j k % 7 = T j i k % 7)
    (hs23 : ∀ i j k, T i j k % 7 = T i k j % 7) (h1 h2 x : Nat) :
    derivC7 n (derivC7 n (fun u => cubicChi7 n (tensorScale6 T) u) h1) h2 x =
      Cyc7.mul (Cyc7.zetaPow (4 * (trilin7 n T h1 h1 h2 + trilin7 n T h1 h2 h2)))
               (chi7 n (tensorVec7 n T h1 h2) x) := by
  have hconj_deriv : ∀ (g : Nat → Cyc7) (h y : Nat),
      derivC7 n (fun u => Cyc7.conj (g u)) h y = Cyc7.conj (derivC7 n g h y) := by
    intro g h y; unfold derivC7; rw [Cyc7.conj_mul]
  have hconj2 : derivC7 n (derivC7 n (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) h1) h2 x =
      Cyc7.conj (derivC7 n (derivC7 n (fun u => cubicChi7 n (tensorScale6 T) u) h1) h2 x) := by
    have hd1 : derivC7 n (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) h1 =
        fun u => Cyc7.conj (derivC7 n (fun v => cubicChi7 n (tensorScale6 T) v) h1 u) :=
      funext (fun u => hconj_deriv _ h1 u)
    rw [hd1, hconj_deriv]
  have hc := cubicChi7_conj_deriv2_of_symm_corrected n T hs12 hs23 h1 h2 x
  rw [hconj2] at hc
  have hcc := congrArg Cyc7.conj hc
  rw [Cyc7.conj_conj, Cyc7.conj_mul, Cyc7.conj_conj, Cyc7.zetaPow_conj] at hcc
  rw [hcc]
  congr 1
  rw [← Cyc7.zetaPow_mod (6 * _), ← Cyc7.zetaPow_mod (4 * _)]
  congr 1
  omega

/-- **MAIN M04 THEOREM 1 (EXACT CUBIC `U^4` SYMMETRY INTEGRATION IDENTITY ON `F_7^n` OVER `Z[ζ_7]`)**:
    For EVERY symmetric 3-tensor `T` over `F_7` (arbitrary nonzero diagonal!) and EVERY signed `f : F_7^n → Int`:
      `∑_{h1, h2 < 7^n} galoisNorm7 (hat7Int (∂_{h2} ∂_{h1} f) (T(h1, h2, ·))) = U3_c7 (f · conj(χ_{6T}))`!
    Holds verbatim despite the sign defect in raw `cubicChi7_conj_deriv2_of_symm`, because `f` is
    `Int`-valued and `Cyc7.galoisNorm` is invariant under `Cyc7.conj`. -/
theorem f7_symm_tensor_spec_eq_u3_cubic (n : Nat) (f : Nat → Int) (T : Nat → Nat → Nat → Nat)
    (hs12 : ∀ i j k, T i j k % 7 = T j i k % 7)
    (hs23 : ∀ i j k, T i j k % 7 = T i k j % 7) :
    intFinSum (fun h1 => intFinSum (fun h2 =>
      Cyc7.galoisNorm (hat7Int n (f7Deriv n (f7Deriv n f h1) h2) (tensorVec7 n T h1 h2))) (7 ^ n)) (7 ^ n) =
    U3_c7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (cubicChi7 n (tensorScale6 T) x))) := by
  unfold U3_c7 U2_c7
  apply intFinSum_congr (7 ^ n); intro h1 _
  apply intFinSum_congr (7 ^ n); intro h2 _
  have hcorr : corrC7 n (derivC7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (Cyc7.conj (cubicChi7 n (tensorScale6 T) x))) h1) h2 =
               Cyc7.mul (Cyc7.zetaPow (3 * (trilin7 n T h1 h1 h2 + trilin7 n T h1 h2 h2)))
                        (Cyc7.conj (hat7Int n (f7Deriv n (f7Deriv n f h1) h2) (tensorVec7 n T h1 h2))) := by
    unfold corrC7 hat7Int
    rw [c7FinSum_conj, ← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n); intro x _
    have h1_e : derivC7 n (fun y => Cyc7.mul (Cyc7.ofInt (f y)) (Cyc7.conj (cubicChi7 n (tensorScale6 T) y))) h1 =
                fun y => Cyc7.mul (derivC7 n (fun u => Cyc7.ofInt (f u)) h1 y)
                                  (derivC7 n (fun u => Cyc7.conj (cubicChi7 n (tensorScale6 T) u)) h1 y) :=
      funext (fun y => derivC7_mul n _ _ h1 y)
    rw [h1_e, derivC7_mul, cubicChi7_conj_deriv2_of_symm_corrected n T hs12 hs23 h1 h2 x]
    have hdf : derivC7 n (derivC7 n (fun u => Cyc7.ofInt (f u)) h1) h2 x =
               Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x) := by
      unfold derivC7 f7Deriv; simp [Cyc7.ofInt, Cyc7.conj, Cyc7.mul]
    have hcf : Cyc7.conj (Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x)) =
               Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x) := by
      simp [Cyc7.ofInt, Cyc7.conj]
    rw [hdf, Cyc7.conj_mul, hcf, ← Cyc7.mul_assoc,
        Cyc7.mul_comm (Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x)) (Cyc7.zetaPow _),
        Cyc7.mul_assoc]
  rw [hcorr, Cyc7.galoisNorm_mul_zetaPow, Cyc7.galoisNorm_conj]

/-- Companion identity for the un-conjugated cubic phase `cubicChi7 n (tensorScale6 T)`. -/
theorem f7_symm_tensor_spec_eq_u3_cubic_unconj (n : Nat) (f : Nat → Int) (T : Nat → Nat → Nat → Nat)
    (hs12 : ∀ i j k, T i j k % 7 = T j i k % 7)
    (hs23 : ∀ i j k, T i j k % 7 = T i k j % 7) :
    intFinSum (fun h1 => intFinSum (fun h2 =>
      Cyc7.galoisNorm (hat7Int n (f7Deriv n (f7Deriv n f h1) h2) (tensorVec7 n T h1 h2))) (7 ^ n)) (7 ^ n) =
    U3_c7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (cubicChi7 n (tensorScale6 T) x)) := by
  unfold U3_c7 U2_c7
  apply intFinSum_congr (7 ^ n); intro h1 _
  apply intFinSum_congr (7 ^ n); intro h2 _
  have hcorr : corrC7 n (derivC7 n (fun x => Cyc7.mul (Cyc7.ofInt (f x)) (cubicChi7 n (tensorScale6 T) x)) h1) h2 =
               Cyc7.mul (Cyc7.zetaPow (4 * (trilin7 n T h1 h1 h2 + trilin7 n T h1 h2 h2)))
                        (hat7Int n (f7Deriv n (f7Deriv n f h1) h2) (tensorVec7 n T h1 h2)) := by
    unfold corrC7 hat7Int
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n); intro x _
    have h1_e : derivC7 n (fun y => Cyc7.mul (Cyc7.ofInt (f y)) (cubicChi7 n (tensorScale6 T) y)) h1 =
                fun y => Cyc7.mul (derivC7 n (fun u => Cyc7.ofInt (f u)) h1 y)
                                  (derivC7 n (fun u => cubicChi7 n (tensorScale6 T) u) h1 y) :=
      funext (fun y => derivC7_mul n _ _ h1 y)
    rw [h1_e, derivC7_mul, cubicChi7_deriv2_of_symm n T hs12 hs23 h1 h2 x]
    have hdf : derivC7 n (derivC7 n (fun u => Cyc7.ofInt (f u)) h1) h2 x =
               Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x) := by
      unfold derivC7 f7Deriv; simp [Cyc7.ofInt, Cyc7.conj, Cyc7.mul]
    rw [hdf, ← Cyc7.mul_assoc,
        Cyc7.mul_comm (Cyc7.ofInt (f7Deriv n (f7Deriv n f h1) h2 x)) (Cyc7.zetaPow _),
        Cyc7.mul_assoc]
  rw [hcorr, Cyc7.galoisNorm_mul_zetaPow]

/-! ### Part 4: MAIN M04 THEOREM 2 — Exact `U^4` => 3D Fiberwise Derivative-Graph Additive Energy on `F_7^n` -/

def diffMult7 (n : Nat) (phi : Nat → Nat) (k r : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun h2 =>
    if decide (f7Sub n h2 h1 = k) && decide (f7Sub n (phi h1) (phi h2) = r) then 1 else 0) (7 ^ n)) (7 ^ n)

def derivGraphEnergy7 (n : Nat) (phi : Nat → Nat) : Int :=
  intFinSum (fun k => intFinSum (fun r => diffMult7 n phi k r * diffMult7 n phi k r) (7 ^ n)) (7 ^ n)

/-- Constructive fixed-selector `U^3` → `U^4` 4th-power Hölder lift (zero `Classical.choice`):
    for ANY fixed frequency map `psi : Nat → Nat → Nat` satisfying the per-fiber `U^3` shift-coupling
    bound on each derivative `d_{h1} f`, derives both 3D fiberwise derivative-graph energy bounds for
    that SAME `psi` (preventing escape to the trivial constant-zero selector). -/
theorem f7_u4_to_3d_deriv_graph_energy_of_selector (n : Nat) (f : Nat → Int) (psi : Nat → Nat → Nat)
    (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1)
    (hpsi : ∀ h1, h1 < 7 ^ n →
      (U3_f7 n (f7Deriv n f h1)) ^ 4 <=
        81 * (7 ^ n : Int) ^ 7 * (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) :
    (U4_f7 n f) ^ 4 <=
      81 * (7 ^ n : Int) ^ 10 * intFinSum (fun h1 => (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) (7 ^ n) ∧
    (U4_f7 n f) ^ 4 <=
      81 * (7 ^ n : Int) ^ 16 * intFinSum (fun h1 => derivGraphEnergy7 n (psi h1)) (7 ^ n) := by
  let M := 7 ^ n
  have hderiv_bd : ∀ h1 x, x < M → -1 <= f7Deriv n f h1 x ∧ f7Deriv n f h1 x <= 1 := by
    intro h1 x hx
    unfold f7Deriv
    have p1 := hb x hx
    have p2 := hb (f7Add n x h1) (f7Add_lt n _ _)
    have hsq : (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) <= 1 := by
      have s1 := int_sq_le_one p1.1 p1.2
      have s2 := int_sq_le_one p2.1 p2.2
      have hre : (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) =
                 (f x * f x) * (f (f7Add n x h1) * f (f7Add n x h1)) := by grind
      rw [hre]
      have hm := Int.mul_le_mul s1 s2 (Cyc7.int_sq_nonneg _) (by omega)
      omega
    constructor
    · by_cases hlt : f x * f (f7Add n x h1) < -1
      · exfalso
        have h2 : 2 <= -(f x * f (f7Add n x h1)) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        have hre : (-(f x * f (f7Add n x h1))) * (-(f x * f (f7Add n x h1))) =
                   (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) := by grind
        omega
      · omega
    · by_cases hgt : 1 < f x * f (f7Add n x h1)
      · exfalso
        have h2 : 2 <= f x * f (f7Add n x h1) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        omega
      · omega
  have hM3_nn : (0 : Int) <= (M : Int) ^ 3 := by
    have hm := Int.natCast_nonneg M
    have h2 := Int.mul_nonneg hm hm
    have h3 := Int.mul_nonneg h2 hm
    have hre : (M : Int) ^ 3 = (M : Int) * (M : Int) * (M : Int) := by grind
    rw [hre]
    exact h3
  have h4 := int_sum_pow4_le (fun h1 => U3_f7 n (f7Deriv n f h1)) M
  constructor
  · have hsum_le : intFinSum (fun h1 => (U3_f7 n (f7Deriv n f h1)) ^ 4) M <=
                   81 * (7 ^ n : Int) ^ 7 *
                     intFinSum (fun h1 => (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) M := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono M
      intro h1 hh1
      have hs := hpsi h1 hh1
      have hre : 81 * (7 ^ n : Int) ^ 7 * ((L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) =
                 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1) := by grind
      rw [hre]
      exact hs
    have hcomb := Int.le_trans h4 (Int.mul_le_mul_of_nonneg_left hsum_le hM3_nn)
    have hre2 : (M : Int) ^ 3 * (81 * (7 ^ n : Int) ^ 7 *
                  intFinSum (fun h1 => (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) M) =
                81 * (7 ^ n : Int) ^ 10 *
                  intFinSum (fun h1 => (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) M := by
      unfold M; grind
    rw [hre2] at hcomb
    exact hcomb
  · have hpow6_le : ∀ a b : Int, 0 <= a → a <= b → a ^ 6 <= b ^ 6 := by
      intro a b ha hab
      have h2 := int_sq_le_sq ha hab
      have h3 := Int.mul_le_mul h2 hab ha (Cyc7.int_sq_nonneg _)
      have h6 := int_sq_le_sq (Int.mul_nonneg (Cyc7.int_sq_nonneg a) ha) h3
      have ha6 : a ^ 6 = (a * a * a) * (a * a * a) := by grind
      have hb6 : b ^ 6 = (b * b * b) * (b * b * b) := by grind
      rw [ha6, hb6]
      exact h6
    have hsum_le : intFinSum (fun h1 => (U3_f7 n (f7Deriv n f h1)) ^ 4) M <=
                   81 * (7 ^ n : Int) ^ 13 * intFinSum (fun h1 => derivGraphEnergy7 n (psi h1)) M := by
      rw [← intFinSum_mul_left]
      apply intFinSum_mono M
      intro h1 hh1
      have hs := hpsi h1 hh1
      have hL2_ub : L2_f7 n (f7Deriv n f h1) <= (7 ^ n : Int) := by
        unfold L2_f7
        have hp : intFinSum (fun x => f7Deriv n f h1 x * f7Deriv n f h1 x) M <=
                  intFinSum (fun _ => (1 : Int)) M :=
          intFinSum_mono M (fun x hx => int_sq_le_one (hderiv_bd h1 x hx).1 (hderiv_bd h1 x hx).2)
        rw [intFinSum_const] at hp
        have hMcast : ((M : Nat) : Int) * 1 = (7 ^ n : Int) := by unfold M; grind
        rw [hMcast] at hp
        exact hp
      have hL2_nn : 0 <= L2_f7 n (f7Deriv n f h1) :=
        intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
      have h6 := hpow6_le _ _ hL2_nn hL2_ub
      have hE_nn : 0 <= derivGraphEnergy7 n (psi h1) :=
        intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _))
      have h81_nn : (0 : Int) <= 81 * (7 ^ n : Int) ^ 7 := by
        have hm := Int.natCast_nonneg (7 ^ n)
        have h7p : (0 : Int) <= (7 ^ n : Int) ^ 7 := by
          have hre7 : (7 ^ n : Int) ^ 7 = ((7 ^ n : Int) ^ 3) * ((7 ^ n : Int) ^ 3) * (7 ^ n : Int) := by grind
          rw [hre7]
          exact Int.mul_nonneg (Cyc7.int_sq_nonneg _) (by grind)
        omega
      have hm1 := Int.mul_le_mul_of_nonneg_left h6 h81_nn
      have hm2 := Int.mul_le_mul_of_nonneg_right hm1 hE_nn
      have hre : 81 * (7 ^ n : Int) ^ 7 * (7 ^ n : Int) ^ 6 * derivGraphEnergy7 n (psi h1) =
                 81 * (7 ^ n : Int) ^ 13 * derivGraphEnergy7 n (psi h1) := by grind
      rw [hre] at hm2
      exact Int.le_trans hs hm2
    have hcomb := Int.le_trans h4 (Int.mul_le_mul_of_nonneg_left hsum_le hM3_nn)
    have hre2 : (M : Int) ^ 3 * (81 * (7 ^ n : Int) ^ 13 * intFinSum (fun h1 => derivGraphEnergy7 n (psi h1)) M) =
                81 * (7 ^ n : Int) ^ 16 * intFinSum (fun h1 => derivGraphEnergy7 n (psi h1)) M := by
      unfold M; grind
    rw [hre2] at hcomb
    exact hcomb

/-- **MAIN M04 THEOREM 2 (EXACT `U^4` => 3D FIBERWISE DERIVATIVE-GRAPH ENERGY ON `F_7^n`)**:
    Given the sharp constant-81 `U^3` fiber shift-coupling bound (`F7_Gowers_U3_ShiftCoupling`),
    lifts it directly to `U^4` via exact 4th-power Hölder over `h1 < 7^n`! -/
theorem f7_u4_to_3d_deriv_graph_energy (n : Nat) (f : Nat → Int)
    (hb : ∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1)
    (hfiber : ∀ g : Nat → Int, (∀ x, x < 7 ^ n → -1 <= g x ∧ g x <= 1) →
      ∃ phi : Nat → Nat, (∀ h, phi h < 7 ^ n) ∧
        (U3_f7 n g) ^ 4 <= 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n g) ^ 6 * derivGraphEnergy7 n phi) :
    ∃ psi : Nat → Nat → Nat, (∀ h1 h2, psi h1 h2 < 7 ^ n) ∧
      (U4_f7 n f) ^ 4 <=
        81 * (7 ^ n : Int) ^ 10 * intFinSum (fun h1 => (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1)) (7 ^ n) ∧
      (U4_f7 n f) ^ 4 <=
        81 * (7 ^ n : Int) ^ 16 * intFinSum (fun h1 => derivGraphEnergy7 n (psi h1)) (7 ^ n) := by
  let M := 7 ^ n
  have hderiv_bd : ∀ h1 x, x < M → -1 <= f7Deriv n f h1 x ∧ f7Deriv n f h1 x <= 1 := by
    intro h1 x hx
    unfold f7Deriv
    have p1 := hb x hx
    have p2 := hb (f7Add n x h1) (f7Add_lt n _ _)
    have hsq : (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) <= 1 := by
      have s1 := int_sq_le_one p1.1 p1.2
      have s2 := int_sq_le_one p2.1 p2.2
      have hre : (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) =
                 (f x * f x) * (f (f7Add n x h1) * f (f7Add n x h1)) := by grind
      rw [hre]
      have hm := Int.mul_le_mul s1 s2 (Cyc7.int_sq_nonneg _) (by omega)
      omega
    constructor
    · by_cases hlt : f x * f (f7Add n x h1) < -1
      · exfalso
        have h2 : 2 <= -(f x * f (f7Add n x h1)) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        have hre : (-(f x * f (f7Add n x h1))) * (-(f x * f (f7Add n x h1))) =
                   (f x * f (f7Add n x h1)) * (f x * f (f7Add n x h1)) := by grind
        omega
      · omega
    · by_cases hgt : 1 < f x * f (f7Add n x h1)
      · exfalso
        have h2 : 2 <= f x * f (f7Add n x h1) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        omega
      · omega
  let hch : ∀ h1, ∃ phi : Nat → Nat, (∀ h, phi h < M) ∧
      (U3_f7 n (f7Deriv n f h1)) ^ 4 <=
        81 * (7 ^ n : Int) ^ 7 * (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n phi :=
    fun h1 => hfiber (f7Deriv n f h1) (hderiv_bd h1)
  let psi : Nat → Nat → Nat := fun h1 => Classical.choose (hch h1)
  have hpsi_spec : ∀ h1, (∀ h2, psi h1 h2 < M) ∧
      (U3_f7 n (f7Deriv n f h1)) ^ 4 <=
        81 * (7 ^ n : Int) ^ 7 * (L2_f7 n (f7Deriv n f h1)) ^ 6 * derivGraphEnergy7 n (psi h1) :=
    fun h1 => Classical.choose_spec (hch h1)
  have hbounds := f7_u4_to_3d_deriv_graph_energy_of_selector n f psi hb (fun h1 _ => (hpsi_spec h1).2)
  exact ⟨psi, fun h1 h2 => (hpsi_spec h1).1 h2, hbounds.1, hbounds.2⟩

/-! ### Part 5: Non-Vacuity & Existential-Witness Audit for `f7_u4_to_3d_deriv_graph_energy` -/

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

theorem f7Neg_zero : ∀ n, f7Neg n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [f7Neg, f7Neg_zero n]

theorem f7Add_neg_self : ∀ n x, f7Add n x (f7Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f7Add, f7Neg]
    have hm : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) % 7 = (7 - x % 7) % 7 := by omega
    have hd : ((7 - x % 7) % 7 + 7 * f7Neg n (x / 7)) / 7 = f7Neg n (x / 7) := by omega
    rw [hm, hd, f7Add_neg_self n (x / 7)]
    omega

theorem f7Sub_eq_iff (n h1 h2 k : Nat) (hh2 : h2 < 7 ^ n) (hk : k < 7 ^ n) :
    f7Sub n h2 h1 = k ↔ h2 = f7Add n k h1 := by
  constructor
  · intro heq
    unfold f7Sub at heq
    calc h2 = f7Add n h2 0 := (f7Add_zero_right n h2 hh2).symm
      _ = f7Add n h2 (f7Add n h1 (f7Neg n h1)) := by rw [f7Add_neg_self]
      _ = f7Add n h2 (f7Add n (f7Neg n h1) h1) := by rw [f7Add_comm n h1 (f7Neg n h1)]
      _ = f7Add n (f7Add n h2 (f7Neg n h1)) h1 := (f7Add_assoc n h2 (f7Neg n h1) h1).symm
      _ = f7Add n k h1 := by rw [heq]
  · intro heq
    subst heq
    unfold f7Sub
    rw [f7Add_assoc, f7Add_neg_self, f7Add_zero_right n k hk]

theorem intFinSum_base7_split (f : Nat → Int) :
    ∀ m, intFinSum f (7 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have h7 : 7 * (m + 1) = 7 * m + 7 := by omega
    rw [h7]
    have hstep : intFinSum f (7 * m + 7) =
        intFinSum f (7 * m) + f (7 * m) + f (7 * m + 1) + f (7 * m + 2) +
        f (7 * m + 3) + f (7 * m + 4) + f (7 * m + 5) + f (7 * m + 6) := by
      simp [intFinSum]
    rw [hstep, intFinSum_base7_split f m]
    have h0 : 0 + 7 * m = 7 * m := by omega
    have h1 : 1 + 7 * m = 7 * m + 1 := by omega
    have h2 : 2 + 7 * m = 7 * m + 2 := by omega
    have h3 : 3 + 7 * m = 7 * m + 3 := by omega
    have h4 : 4 + 7 * m = 7 * m + 4 := by omega
    have h5 : 5 + 7 * m = 7 * m + 5 := by omega
    have h6 : 6 + 7 * m = 7 * m + 6 := by omega
    simp only [intFinSum, h0, h1, h2, h3, h4, h5, h6]
    omega

theorem intFinSum_f7Add_eq :
    ∀ n (f : Nat → Int) (t : Nat), intFinSum (fun x => f (f7Add n x t)) (7 ^ n) = intFinSum f (7 ^ n)
  | 0, f, t => by simp [intFinSum, f7Add]
  | n + 1, f, t => by
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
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

/-- The constant-zero frequency map achieves the maximum possible 2D derivative-graph energy `(7^n)^3`. -/
theorem derivGraphEnergy7_const_zero (n : Nat) :
    derivGraphEnergy7 n (fun _ => 0) = (7 ^ n : Int) ^ 3 := by
  let M := 7 ^ n
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hsub0 : f7Sub n 0 0 = 0 := by
    unfold f7Sub
    rw [f7Neg_zero, f7Add_zero_right n 0 hM_pos]
  have hdiff : ∀ k r, k < M → r < M →
      diffMult7 n (fun _ => 0) k r = if r = 0 then (M : Int) else 0 := by
    intro k r hk _
    unfold diffMult7
    by_cases hr0 : r = 0
    · subst hr0
      simp only [hsub0, decide_true, Bool.and_true, ite_true]
      have hin : ∀ h1, h1 < M →
          intFinSum (fun h2 => if decide (f7Sub n h2 h1 = k) then (1 : Int) else 0) M = 1 := by
        intro h1 _
        have hcon : ∀ h2, h2 < M →
            (if decide (f7Sub n h2 h1 = k) then (1 : Int) else 0) =
            (if h2 = f7Add n k h1 then 1 else 0) := by
          intro h2 hh2
          by_cases heq : h2 = f7Add n k h1
          · have hsub : f7Sub n h2 h1 = k := (f7Sub_eq_iff n h1 h2 k hh2 hk).mpr heq
            rw [hsub]
            simp [heq]
          · have hne : f7Sub n h2 h1 ≠ k := fun h => heq ((f7Sub_eq_iff n h1 h2 k hh2 hk).mp h)
            simp [heq, hne]
        rw [intFinSum_congr M hcon, intFinSum_indicator (fun _ => 1) (f7Add n k h1) M (f7Add_lt n k h1)]
      rw [intFinSum_congr M hin, intFinSum_const]
      omega
    · have hne0 : (0 : Nat) ≠ r := fun h => hr0 h.symm
      simp [hsub0, hr0, hne0, intFinSum_zero]
  unfold derivGraphEnergy7
  have hk_val : ∀ k, k < M →
      intFinSum (fun r => diffMult7 n (fun _ => 0) k r * diffMult7 n (fun _ => 0) k r) M =
      (M : Int) * (M : Int) := by
    intro k hk
    have hr_val : ∀ r, r < M →
        diffMult7 n (fun _ => 0) k r * diffMult7 n (fun _ => 0) k r =
        if r = 0 then (M : Int) * (M : Int) else 0 := by
      intro r hr
      rw [hdiff k r hk hr]
      by_cases hr0 : r = 0 <;> simp [hr0]
    rw [intFinSum_congr M hr_val, intFinSum_indicator (fun _ => (M : Int) * (M : Int)) 0 M hM_pos]
  rw [intFinSum_congr M hk_val, intFinSum_const]
  unfold M
  grind

/-- Elementary `L^2` upper bound `U3_f7 n g ≤ (L2_f7 n g)^4` for any `[-1, 1]`-bounded `g : Nat → Int`. -/
theorem u3_f7_le_L2_pow4 (n : Nat) (g : Nat → Int)
    (hb : ∀ x, x < 7 ^ n → -1 <= g x ∧ g x <= 1) :
    U3_f7 n g <= (L2_f7 n g) ^ 4 := by
  let M := 7 ^ n
  have habs : ∀ x : Int, -(x * x) <= x ∧ x <= x * x := by
    intro x
    match Int.le_total 0 x with
    | Or.inl hx =>
      by_cases hx0 : x = 0
      · subst hx0; omega
      · have h1 : 1 <= x := by omega
        have hm := Int.mul_le_mul_of_nonneg_left h1 hx
        have hsq := Cyc7.int_sq_nonneg x
        omega
    | Or.inr hx =>
      by_cases hx0 : x = 0
      · subst hx0; omega
      · have hnx : 1 <= -x := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hnx (by omega : 0 <= -x)
        have hre : (-x) * (-x) = x * x := by grind
        have hsq := Cyc7.int_sq_nonneg x
        omega
  have hU1_le_L2sq : ∀ (h : Nat → Int), U1_f7 n h <= L2_f7 n h * L2_f7 n h := by
    intro h
    unfold U1_f7 L2_f7
    dsimp only
    have hhi : intFinSum h M <= intFinSum (fun x => h x * h x) M :=
      intFinSum_mono M (fun x _ => (habs (h x)).2)
    have hlo : -intFinSum (fun x => h x * h x) M <= intFinSum h M := by
      have h1 : intFinSum (fun x => -(h x * h x)) M <= intFinSum h M :=
        intFinSum_mono M (fun x _ => (habs (h x)).1)
      have hneg : intFinSum (fun x => -(h x * h x)) M = -intFinSum (fun x => h x * h x) M := by
        have hmul := intFinSum_mul_left (-1) (fun x => h x * h x) M
        have hc : intFinSum (fun x => -(h x * h x)) M = intFinSum (fun x => (-1 : Int) * (h x * h x)) M :=
          intFinSum_congr M (fun _ _ => by omega)
        rw [hc, hmul]; omega
      rw [hneg] at h1
      exact h1
    let S := intFinSum h M
    let L := intFinSum (fun x => h x * h x) M
    change S * S <= L * L
    have hprod : 0 <= (L - S) * (L + S) := Int.mul_nonneg (by omega) (by omega)
    have hre : (L - S) * (L + S) = L * L - S * S := by grind
    omega
  have hderiv_bd : ∀ (u : Nat → Int), (∀ x, x < M → -1 <= u x ∧ u x <= 1) →
      ∀ h x, x < M → -1 <= f7Deriv n u h x ∧ f7Deriv n u h x <= 1 := by
    intro u hu h x hx
    unfold f7Deriv
    have p1 := hu x hx
    have p2 := hu (f7Add n x h) (f7Add_lt n _ _)
    have hsq : (u x * u (f7Add n x h)) * (u x * u (f7Add n x h)) <= 1 := by
      have s1 := int_sq_le_one p1.1 p1.2
      have s2 := int_sq_le_one p2.1 p2.2
      have hre : (u x * u (f7Add n x h)) * (u x * u (f7Add n x h)) =
                 (u x * u x) * (u (f7Add n x h) * u (f7Add n x h)) := by grind
      rw [hre]
      have hm := Int.mul_le_mul s1 s2 (Cyc7.int_sq_nonneg _) (by omega)
      omega
    constructor
    · by_cases hlt : u x * u (f7Add n x h) < -1
      · exfalso
        have h2 : 2 <= -(u x * u (f7Add n x h)) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        have hre : (-(u x * u (f7Add n x h))) * (-(u x * u (f7Add n x h))) =
                   (u x * u (f7Add n x h)) * (u x * u (f7Add n x h)) := by grind
        omega
      · omega
    · by_cases hgt : 1 < u x * u (f7Add n x h)
      · exfalso
        have h2 : 2 <= u x * u (f7Add n x h) := by omega
        have hm := Int.mul_le_mul h2 h2 (by omega) (by omega)
        omega
      · omega
  have hL2_deriv_le : ∀ (u : Nat → Int), (∀ x, x < M → -1 <= u x ∧ u x <= 1) →
      ∀ h, L2_f7 n (f7Deriv n u h) <= L2_f7 n u := by
    intro u hu h
    unfold L2_f7 f7Deriv
    apply intFinSum_mono M
    intro x _
    have p2 := hu (f7Add n x h) (f7Add_lt n _ _)
    have s2 := int_sq_le_one p2.1 p2.2
    have hre : (u x * u (f7Add n x h)) * (u x * u (f7Add n x h)) =
               (u x * u x) * (u (f7Add n x h) * u (f7Add n x h)) := by grind
    rw [hre]
    have hm := Int.mul_le_mul_of_nonneg_left s2 (Cyc7.int_sq_nonneg (u x))
    omega
  have hL2_deriv_sum : ∀ (u : Nat → Int),
      intFinSum (fun h => L2_f7 n (f7Deriv n u h)) M = L2_f7 n u * L2_f7 n u := by
    intro u
    unfold L2_f7 f7Deriv
    rw [intFinSum_swap]
    have hin : ∀ x, x < M →
        intFinSum (fun h => (u x * u (f7Add n x h)) * (u x * u (f7Add n x h))) M =
        (u x * u x) * intFinSum (fun y => u y * u y) M := by
      intro x _
      have hcon : intFinSum (fun h => (u x * u (f7Add n x h)) * (u x * u (f7Add n x h))) M =
                  intFinSum (fun h => (u x * u x) * (u (f7Add n h x) * u (f7Add n h x))) M :=
        intFinSum_congr M (fun h _ => by rw [f7Add_comm n x h]; grind)
      rw [hcon, intFinSum_mul_left, intFinSum_f7Add_eq n (fun y => u y * u y) x]
    rw [intFinSum_congr M hin, intFinSum_mul_right]
  have hL_nn : 0 <= L2_f7 n g := intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
  have hstep1 : ∀ h1, h1 < M →
      U2_f7 n (f7Deriv n g h1) <= (L2_f7 n g * L2_f7 n g) * L2_f7 n (f7Deriv n g h1) := by
    intro h1 _
    let d1 := f7Deriv n g h1
    have hd1_bd := hderiv_bd g hb h1
    have hd1_nn : 0 <= L2_f7 n d1 := intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
    have hd1_le : L2_f7 n d1 <= L2_f7 n g := hL2_deriv_le g hb h1
    have hu2 : U2_f7 n d1 <= L2_f7 n d1 * intFinSum (fun h2 => L2_f7 n (f7Deriv n d1 h2)) M := by
      unfold U2_f7
      rw [← intFinSum_mul_left]
      apply intFinSum_mono M
      intro h2 _
      have h1a := hU1_le_L2sq (f7Deriv n d1 h2)
      have h1b := hL2_deriv_le d1 hd1_bd h2
      have h1c : 0 <= L2_f7 n (f7Deriv n d1 h2) := intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
      exact Int.le_trans h1a (Int.mul_le_mul_of_nonneg_right h1b h1c)
    rw [hL2_deriv_sum d1] at hu2
    have hsq : L2_f7 n d1 * L2_f7 n d1 <= L2_f7 n g * L2_f7 n g := int_sq_le_sq hd1_nn hd1_le
    have hmul := Int.mul_le_mul_of_nonneg_right hsq hd1_nn
    have hre : L2_f7 n d1 * (L2_f7 n d1 * L2_f7 n d1) = (L2_f7 n d1 * L2_f7 n d1) * L2_f7 n d1 := by grind
    rw [hre] at hu2
    exact Int.le_trans hu2 hmul
  have hsum : U3_f7 n g <= (L2_f7 n g * L2_f7 n g) * intFinSum (fun h1 => L2_f7 n (f7Deriv n g h1)) M := by
    unfold U3_f7
    rw [← intFinSum_mul_left]
    exact intFinSum_mono M hstep1
  rw [hL2_deriv_sum g] at hsum
  have hpow4 : (L2_f7 n g) ^ 4 = (L2_f7 n g * L2_f7 n g) * (L2_f7 n g * L2_f7 n g) := by grind
  rw [hpow4]
  exact hsum

/-- Proves that the `hfiber` premise of `f7_u4_to_3d_deriv_graph_energy` holds unconditionally for EVERY
    dimension `n : Nat` (witnessed by the constant-zero map `phi := fun _ => 0` of maximal energy `(7^n)^3`). -/
theorem nonvacuity_f7_u4_to_3d_deriv_graph_energy_hfiber (n : Nat) :
    ∀ g : Nat → Int, (∀ x, x < 7 ^ n → -1 <= g x ∧ g x <= 1) →
      ∃ phi : Nat → Nat, (∀ h, phi h < 7 ^ n) ∧
        (U3_f7 n g) ^ 4 <= 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n g) ^ 6 * derivGraphEnergy7 n phi := by
  intro g hg
  let M := 7 ^ n
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  refine ⟨fun _ => 0, fun _ => hM_pos, ?_⟩
  rw [derivGraphEnergy7_const_zero n]
  have hU3_nn : 0 <= U3_f7 n g :=
    intFinSum_nonneg M (fun _ _ => intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _))
  have hU3_ub : U3_f7 n g <= (L2_f7 n g) ^ 4 := u3_f7_le_L2_pow4 n g hg
  have hL_nn : 0 <= L2_f7 n g := intFinSum_nonneg M (fun _ _ => Cyc7.int_sq_nonneg _)
  have hL_ub : L2_f7 n g <= (7 ^ n : Int) := by
    unfold L2_f7
    have hp : intFinSum (fun x => g x * g x) M <= intFinSum (fun _ => (1 : Int)) M :=
      intFinSum_mono M (fun x hx => int_sq_le_one (hg x hx).1 (hg x hx).2)
    rw [intFinSum_const] at hp
    have hMcast : ((M : Nat) : Int) * 1 = (7 ^ n : Int) := by unfold M; grind
    rw [hMcast] at hp
    exact hp
  have hU3_2 := int_sq_le_sq hU3_nn hU3_ub
  have hU3_4 := int_sq_le_sq (Cyc7.int_sq_nonneg (U3_f7 n g)) hU3_2
  have hU3_p4 : (U3_f7 n g) ^ 4 = (U3_f7 n g * U3_f7 n g) * (U3_f7 n g * U3_f7 n g) := by grind
  have hL_p16 : (((L2_f7 n g) ^ 4) * ((L2_f7 n g) ^ 4)) * (((L2_f7 n g) ^ 4) * ((L2_f7 n g) ^ 4)) =
                (L2_f7 n g) ^ 10 * (L2_f7 n g) ^ 6 := by grind
  rw [← hU3_p4, hL_p16] at hU3_4
  have hpow10 : (L2_f7 n g) ^ 10 <= (7 ^ n : Int) ^ 10 := by
    have h2 := int_sq_le_sq hL_nn hL_ub
    have h4 := int_sq_le_sq (Cyc7.int_sq_nonneg _) h2
    have h5 := Int.mul_le_mul h4 hL_ub hL_nn (Cyc7.int_sq_nonneg _)
    have h10 := int_sq_le_sq (Int.mul_nonneg (Cyc7.int_sq_nonneg _) hL_nn) h5
    have hreL : (L2_f7 n g) ^ 10 =
        (((L2_f7 n g * L2_f7 n g) * (L2_f7 n g * L2_f7 n g)) * L2_f7 n g) *
        (((L2_f7 n g * L2_f7 n g) * (L2_f7 n g * L2_f7 n g)) * L2_f7 n g) := by grind
    have hreR : (7 ^ n : Int) ^ 10 =
        ((((7 ^ n : Int) * (7 ^ n : Int)) * ((7 ^ n : Int) * (7 ^ n : Int))) * (7 ^ n : Int)) *
        ((((7 ^ n : Int) * (7 ^ n : Int)) * ((7 ^ n : Int) * (7 ^ n : Int))) * (7 ^ n : Int)) := by grind
    rw [hreL, hreR]
    exact h10
  have hL6_nn : 0 <= (L2_f7 n g) ^ 6 := by
    have hre : (L2_f7 n g) ^ 6 = ((L2_f7 n g) ^ 3) * ((L2_f7 n g) ^ 3) := by grind
    rw [hre]; exact Cyc7.int_sq_nonneg _
  have hstep := Int.le_trans hU3_4 (Int.mul_le_mul_of_nonneg_right hpow10 hL6_nn)
  have hM10_nn : (0 : Int) <= (7 ^ n : Int) ^ 10 := by
    have hre : (7 ^ n : Int) ^ 10 = ((7 ^ n : Int) ^ 5) * ((7 ^ n : Int) ^ 5) := by grind
    rw [hre]; exact Cyc7.int_sq_nonneg _
  have hprod_nn : 0 <= (7 ^ n : Int) ^ 10 * (L2_f7 n g) ^ 6 := Int.mul_nonneg hM10_nn hL6_nn
  have hreR : 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n g) ^ 6 * (7 ^ n : Int) ^ 3 =
              81 * ((7 ^ n : Int) ^ 10 * (L2_f7 n g) ^ 6) := by grind
  rw [hreR]
  omega

/-- All-dimension non-vacuity witness for `f7_u4_to_3d_deriv_graph_energy`:
    for every `n : Nat`, the constant function `f ≡ 1` and `nonvacuity_f7_u4_to_3d_deriv_graph_energy_hfiber n`
    jointly satisfy all hypotheses of `f7_u4_to_3d_deriv_graph_energy` (and yield a concrete conclusion). -/
theorem nonvacuity_f7_u4_to_3d_deriv_graph_energy (n : Nat) :
    ∃ f : Nat → Int,
      (∀ x, x < 7 ^ n → -1 <= f x ∧ f x <= 1) ∧
      (∀ g : Nat → Int, (∀ x, x < 7 ^ n → -1 <= g x ∧ g x <= 1) →
        ∃ phi : Nat → Nat, (∀ h, phi h < 7 ^ n) ∧
          (U3_f7 n g) ^ 4 <= 81 * (7 ^ n : Int) ^ 7 * (L2_f7 n g) ^ 6 * derivGraphEnergy7 n phi) := by
  refine ⟨fun _ => 1, ?_, nonvacuity_f7_u4_to_3d_deriv_graph_energy_hfiber n⟩
  intro _ _
  dsimp only
  exact ⟨by omega, by omega⟩

end Erdos142.F7GowersU4ShiftCoupling
