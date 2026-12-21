set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M042 — Exact `Z[ζ_7]` Phase-Correlation Density Increment & Diagonal Quadratic/Cubic Level-Set Equidistribution on `F_7^n`

- **Original atlas filename:** `F7_Cubic_LevelSet_Increment.lean`
- **Namespace:** `Erdos142.F7CubicLevelSet`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to proof-engineering and tactic-parsing issues: an unused
`Nat.mod_mod` simp argument warning in `Cyc7.zetaPow_mod`; single-line semicolon `;`
chaining multiple `have ... := by omega` bindings in `c7FinSum_base7_split`,
`zero_sum7_sq_le_42_max`, `f7_diagQuad_gauss_norm`, and `f7_diagCubic_weyl_norm_bound`;
`refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩` applied after `simp` had already discharged five of
the six equalities in `phaseCorr7_eq_levelExcess` and `phaseSum7_eq_levelCard`;
insufficient `split` depth for the 7-element argmax in `f7_phase_corr_levelset_increment`;
a misaligned associativity/commutativity rewrite chain in `f7_diagQuad_gauss_norm`;
and missing `Int.natCast_pow` bridges between `((7 ^ n : Nat) : Int)` and `(7 : Int) ^ n`.
No mathematical defects were found in any of the 46 original theorem statements. All 46
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by six supplementary verification theorems:
`Cyc7.weylCubic1_sos_ring_identity` (exhibiting the exact ring identity
`W1_base^2 + v1_sos^2 + v2_sos^2 = 26` and self-conjugacy in `Z[ζ_7]`),
`f7_phase_corr_constant_147_sharp` (witnessing sharpness of the constant `147` at
`n = 1`), `nonvacuity_diag_nondeg7` (confirming satisfiability of the non-degeneracy
hypothesis in every dimension `n : Nat`), `f7_diagQuad_levelset_size_bound_sharp` and
`f7_diagQuad_levelset_size_bound_sharp_attained` (individual quadratic level-set bound
`(7 * |Q^{-1}(r)| - 7^n)^2 <= 36 * 7^n`, attained at `n = 2`, `r = 0`), and
`f7_diagCubic_levelset_size_bound_sharp` (individual diagonal cubic level-set bound
`(7 * |C^{-1}(r)| - 7^n)^2 <= 36 * 26^n`, attained at `n = 0`, `r = 0`).

**Exact formal boundary:** This module machine-checks (1) the exact cyclotomic ring
`Z[ζ_7]`, conjugation, the order-3 Galois automorphism `σ_2`, the Galois norm
`galoisNorm(u) = (1/2) Tr(u * conj u)`, the Parseval-7 norm identity
`2 * galoisNorm (∑_{r<7} c_r ζ_7^r) = 7 * ∑ c_r^2 - (∑ c_r)^2`, and the exact 2-term
integral SOS contraction `galoisNorm (W1 * u) <= 26 * galoisNorm u` across the entire
`σ_2`-orbit of the 1D cubic Weyl sum `W_1 = 1 + 3ζ_7 + 3ζ_7^6`; (2) the sharp 7-element
zero-sum bound `∑ c_r^2 <= 42 * M^2` and the constant-147 phase-correlation-to-level-set
density increment for arbitrary phases `P : F_7^n -> F_7`; and (3) exact `n`-dimensional
diagonal quadratic Gauss sum norms `G_n * conj G_n = 7^n`, exact diagonal quadratic
level-set variance `6 * 7^{n+1}`, and exponential Weyl-norm (`<= 3 * 26^n`) and
level-set variance (`<= 42 * 26^n`) bounds for all nondegenerate diagonal cubics on
`F_7^n`. Exponential decay of diagonal cubic Weyl sums over `F_7^n` is a classical
finite-field exponential-sum fact (indeed `|W_1|^2 <= (1 + 6 cos(2π/7))^2 ≈ 22.48 < 26`);
the contribution here is a self-contained, zero-real-number algebraic formalization in
Lean 4 Core. General non-diagonal cubic forms on `F_7^n`, Gowers `U^4` inverse theory,
and multi-round density-increment iteration are not formalized here.
-/

namespace Erdos142.F7CubicLevelSet

/-! ### Part 1: Exact `Z[ζ_7]` Ring, `galois2` Automorphism, Parseval-7 & 2-Term Cubic SOS Contraction -/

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

theorem conj_mul (u v : Cyc7) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem galois2_mul (u v : Cyc7) : galois2 (mul u v) = mul (galois2 u) (galois2 v) := by
  cases u; cases v; simp [galois2, mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem galois2_cube (u : Cyc7) : galois2 (galois2 (galois2 u)) = u := by
  cases u; simp [galois2]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem galoisNorm_galois2 (u : Cyc7) : galoisNorm (galois2 u) = galoisNorm u := by
  cases u; unfold galoisNorm mul conj galois2; dsimp only; grind

theorem galoisNorm_ofInt (c : Int) : galoisNorm (ofInt c) = 3 * (c * c) := by
  unfold galoisNorm mul conj ofInt; dsimp only; grind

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
      unfold galoisNorm mul conj; dsimp only; grind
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

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 7, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 7, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 7, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

/-- **EXACT PARSEVAL-7 CYCLOTOMIC NORM IDENTITY**:
    `2 * galoisNorm (∑_{r<7} c_r * ζ_7^r) = 7 * ∑_{r<7} c_r^2 - (∑_{r<7} c_r)^2`. -/
theorem parseval7_gnorm (c0 c1 c2 c3 c4 c5 c6 : Int) :
    let u : Cyc7 := ⟨c0 - c6, c1 - c6, c2 - c6, c3 - c6, c4 - c6, c5 - c6⟩
    2 * galoisNorm u =
      7 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) -
      (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) := by
  dsimp only
  unfold galoisNorm mul conj
  dsimp only
  grind

/-- Exact 2-term `Z[ζ_7]` SOS contraction witnesses for the 1D cubic Weyl sum
    `W_1 = 1 + 3ζ_7 + 3ζ_7^6`. -/
def W1_base : Cyc7 := ⟨-2, 0, -3, -3, -3, -3⟩
def v1_sos  : Cyc7 := ⟨-3, 0, 0, -1, -1, 0⟩
def v2_sos  : Cyc7 := ⟨-1, 0, 1, 0, 0, 1⟩

/-- Supplementary ring identity witnessing self-conjugacy of `W1_base`, `v1_sos`, `v2_sos`
    and the exact identity `W1_base^2 + v1_sos^2 + v2_sos^2 = 26` in `Z[ζ_7]`. -/
theorem weylCubic1_sos_ring_identity :
    conj W1_base = W1_base ∧
    conj v1_sos = v1_sos ∧
    conj v2_sos = v2_sos ∧
    add (add (mul W1_base W1_base) (mul v1_sos v1_sos)) (mul v2_sos v2_sos) = ofInt 26 := by
  decide

/-- **EXACT 2-TERM `Z[ζ_7]` SOS CONTRACTION FOR THE 1D CUBIC WEYL SUM `W_1 = 1 + 3ζ_7 + 3ζ_7^6`**:
    `26 * galoisNorm u - galoisNorm (W_1 * u) = galoisNorm (v_1 * u) + galoisNorm (v_2 * u) >= 0`. -/
theorem weylCubic1_base_contraction (u : Cyc7) :
    galoisNorm (mul W1_base u) <= 26 * galoisNorm u := by
  have h1 := galoisNorm_nonneg (mul v1_sos u)
  have h2 := galoisNorm_nonneg (mul v2_sos u)
  have hid : 26 * galoisNorm u - galoisNorm (mul W1_base u) =
             galoisNorm (mul v1_sos u) + galoisNorm (mul v2_sos u) := by
    cases u; unfold galoisNorm mul conj W1_base v1_sos v2_sos; dsimp only; grind
  omega

/-- Lifts the `26`-contraction to the entire `galois2` orbit (`W1(a)` for all `a ∈ {1..6}`). -/
theorem weylCubic1_gal2_contraction (u : Cyc7) :
    galoisNorm (mul (galois2 W1_base) u) <= 26 * galoisNorm u := by
  let w := galois2 (galois2 u)
  have hu : u = galois2 w := by
    unfold w
    exact (galois2_cube u).symm
  rw [hu, ← galois2_mul, galoisNorm_galois2, galoisNorm_galois2]
  exact weylCubic1_base_contraction w

theorem weylCubic1_gal2_sq_contraction (u : Cyc7) :
    galoisNorm (mul (galois2 (galois2 W1_base)) u) <= 26 * galoisNorm u := by
  let w := galois2 u
  have hu : u = galois2 (galois2 w) := by
    unfold w
    exact (galois2_cube u).symm
  rw [hu, ← galois2_mul, ← galois2_mul, galoisNorm_galois2, galoisNorm_galois2,
      galoisNorm_galois2, galoisNorm_galois2]
  exact weylCubic1_base_contraction w

end Cyc7

/-! ### Part 2: Sharp 7-Element Zero-Sum Bound & Constant-147 Phase-Correlation Level-Set Increment -/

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

theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_sub f g k]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_const (c : Int) :
    ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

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

/-- **SHARP 7-ELEMENT ZERO-SUM BOUND (`∑_{r<7} c_r^2 <= 42 * M^2`, tight at `(1,1,1,1,1,1,-6)`)**. -/
theorem zero_sum7_sq_le_42_max (c0 c1 c2 c3 c4 c5 c6 M : Int)
    (hsum : c0 + c1 + c2 + c3 + c4 + c5 + c6 = 0)
    (h0 : c0 <= M) (h1 : c1 <= M) (h2 : c2 <= M) (h3 : c3 <= M) (h4 : c4 <= M) (h5 : c5 <= M) (h6 : c6 <= M) :
    c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6 <= 42 * (M * M) := by
  let d0 := M - c0
  let d1 := M - c1
  let d2 := M - c2
  let d3 := M - c3
  let d4 := M - c4
  let d5 := M - c5
  let d6 := M - c6
  have p0 : 0 <= d0 := by omega
  have p1 : 0 <= d1 := by omega
  have p2 : 0 <= d2 := by omega
  have p3 : 0 <= d3 := by omega
  have p4 : 0 <= d4 := by omega
  have p5 : 0 <= d5 := by omega
  have p6 : 0 <= d6 := by omega
  have hcross : 0 <=
      d0*d1 + d0*d2 + d0*d3 + d0*d4 + d0*d5 + d0*d6 +
      d1*d2 + d1*d3 + d1*d4 + d1*d5 + d1*d6 +
      d2*d3 + d2*d4 + d2*d5 + d2*d6 +
      d3*d4 + d3*d5 + d3*d6 + d4*d5 + d4*d6 + d5*d6 := by
    have _ := Int.mul_nonneg p0 p1
    have _ := Int.mul_nonneg p0 p2
    have _ := Int.mul_nonneg p0 p3
    have _ := Int.mul_nonneg p0 p4
    have _ := Int.mul_nonneg p0 p5
    have _ := Int.mul_nonneg p0 p6
    have _ := Int.mul_nonneg p1 p2
    have _ := Int.mul_nonneg p1 p3
    have _ := Int.mul_nonneg p1 p4
    have _ := Int.mul_nonneg p1 p5
    have _ := Int.mul_nonneg p1 p6
    have _ := Int.mul_nonneg p2 p3
    have _ := Int.mul_nonneg p2 p4
    have _ := Int.mul_nonneg p2 p5
    have _ := Int.mul_nonneg p2 p6
    have _ := Int.mul_nonneg p3 p4
    have _ := Int.mul_nonneg p3 p5
    have _ := Int.mul_nonneg p3 p6
    have _ := Int.mul_nonneg p4 p5
    have _ := Int.mul_nonneg p4 p6
    have _ := Int.mul_nonneg p5 p6
    omega
  have hid :
      42 * (M * M) - (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 + c5 * c5 + c6 * c6) =
      2 * (d0*d1 + d0*d2 + d0*d3 + d0*d4 + d0*d5 + d0*d6 +
           d1*d2 + d1*d3 + d1*d4 + d1*d5 + d1*d6 +
           d2*d3 + d2*d4 + d2*d5 + d2*d6 +
           d3*d4 + d3*d5 + d3*d6 + d4*d5 + d4*d6 + d5*d6) := by
    unfold d0 d1 d2 d3 d4 d5 d6
    grind
  omega

/-- General phase correlation and mod-7 level-set cardinalities on `F_7^n`. -/
def setCard7 (n : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun x => indInt (A x)) (7 ^ n)

def levelCard7 (n : Nat) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if P x % 7 = r then 1 else 0) (7 ^ n)

def levelInterCard7 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if A x && decide (P x % 7 = r) then 1 else 0) (7 ^ n)

def balFn7 (n : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (7 ^ n : Int) * indInt (A x) - setCard7 n A

def phaseCorr7 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (balFn7 n A x)) (Cyc7.zetaPow (P x))) (7 ^ n)

def levelExcess7 (n : Nat) (A : Nat → Bool) (P : Nat → Nat) (r : Nat) : Int :=
  (7 ^ n : Int) * levelInterCard7 n A P r - setCard7 n A * levelCard7 n P r

theorem levelExcess7_sum_zero (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    levelExcess7 n A P 0 + levelExcess7 n A P 1 + levelExcess7 n A P 2 + levelExcess7 n A P 3 +
    levelExcess7 n A P 4 + levelExcess7 n A P 5 + levelExcess7 n A P 6 = 0 := by
  have haux : ∀ k,
      intFinSum (fun x => if P x % 7 = 0 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 1 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 2 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 3 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 4 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 5 then balFn7 n A x else 0) k +
      intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k =
      intFinSum (balFn7 n A) k := by
    intro k
    induction k with
    | zero => simp [intFinSum]
    | succ q ihq =>
      simp only [intFinSum]
      have hm : P q % 7 = 0 ∨ P q % 7 = 1 ∨ P q % 7 = 2 ∨ P q % 7 = 3 ∨
                P q % 7 = 4 ∨ P q % 7 = 5 ∨ P q % 7 = 6 := by omega
      match hm with
      | Or.inl h => simp [h]; omega
      | Or.inr (Or.inl h) => simp [h]; omega
      | Or.inr (Or.inr (Or.inl h)) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) => simp [h]; omega
  have hbal_eq : ∀ r, levelExcess7 n A P r =
      intFinSum (fun x => if P x % 7 = r then balFn7 n A x else 0) (7 ^ n) := by
    intro r
    unfold levelExcess7 levelInterCard7 levelCard7 balFn7
    rw [← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_sub]
    apply intFinSum_congr (7 ^ n)
    intro x _
    cases A x <;> by_cases h : P x % 7 = r <;> simp [h, indInt]
  rw [hbal_eq 0, hbal_eq 1, hbal_eq 2, hbal_eq 3, hbal_eq 4, hbal_eq 5, hbal_eq 6, haux (7 ^ n)]
  unfold balFn7
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
  unfold setCard7
  have hcast : ((7 ^ n : Nat) : Int) = (7 ^ n : Int) := by
    rw [Int.natCast_pow]
    rfl
  rw [hcast]
  grind

theorem phaseCorr7_eq_levelExcess (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    phaseCorr7 n A P =
      ⟨levelExcess7 n A P 0 - levelExcess7 n A P 6,
       levelExcess7 n A P 1 - levelExcess7 n A P 6,
       levelExcess7 n A P 2 - levelExcess7 n A P 6,
       levelExcess7 n A P 3 - levelExcess7 n A P 6,
       levelExcess7 n A P 4 - levelExcess7 n A P 6,
       levelExcess7 n A P 5 - levelExcess7 n A P 6⟩ := by
  have hbal_eq : ∀ r, levelExcess7 n A P r =
      intFinSum (fun x => if P x % 7 = r then balFn7 n A x else 0) (7 ^ n) := by
    intro r
    unfold levelExcess7 levelInterCard7 levelCard7 balFn7
    rw [← intFinSum_mul_left, ← intFinSum_mul_left, ← intFinSum_sub]
    apply intFinSum_congr (7 ^ n)
    intro x _
    cases A x <;> by_cases h : P x % 7 = r <;> simp [h, indInt]
  rw [hbal_eq 0, hbal_eq 1, hbal_eq 2, hbal_eq 3, hbal_eq 4, hbal_eq 5, hbal_eq 6]
  unfold phaseCorr7
  have hgen : ∀ k,
      c7FinSum (fun x => Cyc7.mul (Cyc7.ofInt (balFn7 n A x)) (Cyc7.zetaPow (P x))) k =
      ⟨intFinSum (fun x => if P x % 7 = 0 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k,
       intFinSum (fun x => if P x % 7 = 1 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k,
       intFinSum (fun x => if P x % 7 = 2 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k,
       intFinSum (fun x => if P x % 7 = 3 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k,
       intFinSum (fun x => if P x % 7 = 4 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k,
       intFinSum (fun x => if P x % 7 = 5 then balFn7 n A x else 0) k - intFinSum (fun x => if P x % 7 = 6 then balFn7 n A x else 0) k⟩ := by
    intro k
    induction k with
    | zero => simp [c7FinSum, intFinSum, Cyc7.zero]
    | succ q ihq =>
      simp only [c7FinSum, intFinSum]
      rw [ihq]
      have hm : P q % 7 = 0 ∨ P q % 7 = 1 ∨ P q % 7 = 2 ∨ P q % 7 = 3 ∨
                P q % 7 = 4 ∨ P q % 7 = 5 ∨ P q % 7 = 6 := by omega
      unfold Cyc7.zetaPow
      match hm with
      | Or.inl h =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.one]
        omega
      | Or.inr (Or.inl h) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z1]
        omega
      | Or.inr (Or.inr (Or.inl h)) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z2]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z3]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z4]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z5]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.mul, Cyc7.ofInt, Cyc7.z6]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  exact hgen (7 ^ n)

/-- **MAIN THEOREM 1 (SHARP CONSTANT-147 PHASE CORRELATION => MOD-7 LEVEL-SET INCREMENT)**:
    Works for any phase map `P : F_7^n -> F_7` (linear, quadratic, cubic, or arbitrary degree `d`). -/
theorem f7_phase_corr_levelset_increment (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    ∃ r, r < 7 ∧
      setCard7 n A * levelCard7 n P r <= (7 ^ n : Int) * levelInterCard7 n A P r ∧
      Cyc7.galoisNorm (phaseCorr7 n A P) <=
        147 * (((7 ^ n : Int) * levelInterCard7 n A P r - setCard7 n A * levelCard7 n P r) *
               ((7 ^ n : Int) * levelInterCard7 n A P r - setCard7 n A * levelCard7 n P r)) := by
  let c : Nat → Int := fun r => levelExcess7 n A P r
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = 0 := levelExcess7_sum_zero n A P
  have hmax_ex : ∃ r, r < 7 ∧ c 0 <= c r ∧ c 1 <= c r ∧ c 2 <= c r ∧ c 3 <= c r ∧ c 4 <= c r ∧ c 5 <= c r ∧ c 6 <= c r := by
    let r01 := if c 0 <= c 1 then 1 else 0
    have hr01 : r01 < 7 ∧ c 0 <= c r01 ∧ c 1 <= c r01 := by
      dsimp only [r01]; split <;> omega
    let r23 := if c 2 <= c 3 then 3 else 2
    have hr23 : r23 < 7 ∧ c 2 <= c r23 ∧ c 3 <= c r23 := by
      dsimp only [r23]; split <;> omega
    let r45 := if c 4 <= c 5 then 5 else 4
    have hr45 : r45 < 7 ∧ c 4 <= c r45 ∧ c 5 <= c r45 := by
      dsimp only [r45]; split <;> omega
    let r03 := if c r01 <= c r23 then r23 else r01
    have hr03 : r03 < 7 ∧ c r01 <= c r03 ∧ c r23 <= c r03 := by
      dsimp only [r03]; split <;> omega
    let r46 := if c r45 <= c 6 then 6 else r45
    have hr46 : r46 < 7 ∧ c r45 <= c r46 ∧ c 6 <= c r46 := by
      dsimp only [r46]; split <;> omega
    let rbest := if c r03 <= c r46 then r46 else r03
    have hrbest : rbest < 7 ∧ c r03 <= c rbest ∧ c r46 <= c rbest := by
      dsimp only [rbest]; split <;> omega
    exact ⟨rbest, hrbest.1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  match hmax_ex with
  | ⟨r, hr, h0, h1, h2, h3, h4, h5, h6⟩ =>
    have hcr_nn : 0 <= c r := by omega
    have hsq := zero_sum7_sq_le_42_max (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c r) hsum h0 h1 h2 h3 h4 h5 h6
    have hp7 := Cyc7.parseval7_gnorm (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    dsimp only at hp7
    rw [← phaseCorr7_eq_levelExcess n A P, hsum] at hp7
    refine ⟨r, hr, ?_, ?_⟩
    · unfold c levelExcess7 at hcr_nn; omega
    · change Cyc7.galoisNorm (phaseCorr7 n A P) <= 147 * (c r * c r); omega

/-- Supplementary sharpness witness: the constant `147` in `f7_phase_corr_levelset_increment`
    is exact and attained at `n = 1` with `A = {0,1,2,3,4,5}`, `P(x) = x`, where
    `galoisNorm (phaseCorr7 1 A P) = 147` and `max_{r<7} levelExcess7 1 A P r = 1`. -/
theorem f7_phase_corr_constant_147_sharp :
    let A : Nat → Bool := fun x => decide (x ≠ 6)
    let P : Nat → Nat := fun x => x
    Cyc7.galoisNorm (phaseCorr7 1 A P) = 147 ∧
    ∀ r : Fin 7, levelExcess7 1 A P r.val <= 1 := by
  decide

/-! ### Part 3: Exact nD Quadratic Gauss Sum & Exponential Cubic Weyl Equidistribution on `F_7^n` -/

def diagQuad7 (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (a n * (x % 7) * (x % 7) + diagQuad7 a n (x / 7)) % 7

def gaussSum7 (n : Nat) (a : Nat → Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.zetaPow (diagQuad7 a n x)) (7 ^ n)

def diagCubic7 (c : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (c n * (x % 7) * (x % 7) * (x % 7) + diagCubic7 c n (x / 7)) % 7

def weylCubicSum7 (n : Nat) (c : Nat → Nat) : Cyc7 :=
  c7FinSum (fun x => Cyc7.zetaPow (diagCubic7 c n x)) (7 ^ n)

theorem gaussSum1_7_norm_fin :
    ∀ a : Fin 7, a.val ≠ 0 →
      let g := c7FinSum (fun r => Cyc7.zetaPow (a.val * r * r)) 7
      Cyc7.mul g (Cyc7.conj g) = Cyc7.ofInt 7 := by
  decide

/-- **MAIN THEOREM 2 (EXACT nD QUADRATIC GAUSS SUM NORM ON `F_7^n`: `G_n * conj G_n = ofInt (7^n)`)**. -/
theorem f7_diagQuad_gauss_norm (a : Nat → Nat) :
    ∀ n, (∀ i, i < n → a i % 7 ≠ 0) →
      Cyc7.mul (gaussSum7 n a) (Cyc7.conj (gaussSum7 n a)) = Cyc7.ofInt (7 ^ n : Int)
  | 0, _ => by
    simp [gaussSum7, c7FinSum, diagQuad7, Cyc7.zetaPow, Cyc7.zero_add,
          Cyc7.mul, Cyc7.conj, Cyc7.one, Cyc7.ofInt]
  | n + 1, ha => by
    have ih := f7_diagQuad_gauss_norm a n (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    have hfac : gaussSum7 (n + 1) a =
                Cyc7.mul (c7FinSum (fun r => Cyc7.zetaPow ((a n % 7) * r * r)) 7) (gaussSum7 n a) := by
      unfold gaussSum7
      rw [h7, c7FinSum_base7_split]
      have hsp : ∀ r, r < 7 →
          c7FinSum (fun q => Cyc7.zetaPow (diagQuad7 a (n + 1) (r + 7 * q))) (7 ^ n) =
          Cyc7.mul (Cyc7.zetaPow ((a n % 7) * r * r)) (c7FinSum (fun q => Cyc7.zetaPow (diagQuad7 a n q)) (7 ^ n)) := by
        intro r hr
        rw [← c7FinSum_mul_left]
        apply c7FinSum_congr (7 ^ n)
        intro q _
        simp only [diagQuad7]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]
        congr 1
        rw [← Cyc7.zetaPow_mod (a n * r * r), ← Cyc7.zetaPow_mod ((a n % 7) * r * r)]
        congr 1
        simp [Nat.mul_mod]
      rw [c7FinSum_congr 7 hsp, c7FinSum_mul_right]
    rw [hfac, Cyc7.conj_mul]
    have h4m : ∀ x1 y1 x2 y2 : Cyc7,
        Cyc7.mul (Cyc7.mul x1 y1) (Cyc7.mul x2 y2) = Cyc7.mul (Cyc7.mul x1 x2) (Cyc7.mul y1 y2) := by
      intro x1 y1 x2 y2
      rw [Cyc7.mul_assoc, ← Cyc7.mul_assoc y1 x2 y2, Cyc7.mul_comm y1 x2,
          Cyc7.mul_assoc x2 y1 y2, ← Cyc7.mul_assoc x1 x2]
    rw [h4m, ih]
    have h1d := gaussSum1_7_norm_fin ⟨a n % 7, Nat.mod_lt _ (by omega)⟩ (ha n (Nat.lt_succ_self n))
    dsimp only at h1d
    rw [h1d]
    have hp : (7 : Int) * (7 ^ n : Int) = (7 ^ (n + 1) : Int) := by
      rw [Int.pow_succ]
      grind
    simp [Cyc7.ofInt, Cyc7.mul, hp]

theorem phaseSum7_eq_levelCard (n : Nat) (P : Nat → Nat) :
    c7FinSum (fun x => Cyc7.zetaPow (P x)) (7 ^ n) =
      ⟨levelCard7 n P 0 - levelCard7 n P 6, levelCard7 n P 1 - levelCard7 n P 6,
       levelCard7 n P 2 - levelCard7 n P 6, levelCard7 n P 3 - levelCard7 n P 6,
       levelCard7 n P 4 - levelCard7 n P 6, levelCard7 n P 5 - levelCard7 n P 6⟩ := by
  unfold levelCard7
  have hgen : ∀ k, c7FinSum (fun x => Cyc7.zetaPow (P x)) k =
      ⟨intFinSum (fun x => if P x % 7 = 0 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k,
       intFinSum (fun x => if P x % 7 = 1 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k,
       intFinSum (fun x => if P x % 7 = 2 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k,
       intFinSum (fun x => if P x % 7 = 3 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k,
       intFinSum (fun x => if P x % 7 = 4 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k,
       intFinSum (fun x => if P x % 7 = 5 then 1 else 0) k - intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k⟩ := by
    intro k
    induction k with
    | zero => simp [c7FinSum, intFinSum, Cyc7.zero]
    | succ q ihq =>
      simp only [c7FinSum, intFinSum]
      rw [ihq]
      have hm : P q % 7 = 0 ∨ P q % 7 = 1 ∨ P q % 7 = 2 ∨ P q % 7 = 3 ∨
                P q % 7 = 4 ∨ P q % 7 = 5 ∨ P q % 7 = 6 := by omega
      unfold Cyc7.zetaPow
      match hm with
      | Or.inl h =>
        rw [h]
        simp [Cyc7.add, Cyc7.one]
        omega
      | Or.inr (Or.inl h) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z1]
        omega
      | Or.inr (Or.inr (Or.inl h)) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z2]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z3]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z4]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z5]
        omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) =>
        rw [h]
        simp [Cyc7.add, Cyc7.z6]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  exact hgen (7 ^ n)

theorem levelCard7_sum_total (n : Nat) (P : Nat → Nat) :
    levelCard7 n P 0 + levelCard7 n P 1 + levelCard7 n P 2 + levelCard7 n P 3 +
    levelCard7 n P 4 + levelCard7 n P 5 + levelCard7 n P 6 = (7 ^ n : Int) := by
  unfold levelCard7
  have hgen : ∀ k,
      intFinSum (fun x => if P x % 7 = 0 then 1 else 0) k + intFinSum (fun x => if P x % 7 = 1 then 1 else 0) k +
      intFinSum (fun x => if P x % 7 = 2 then 1 else 0) k + intFinSum (fun x => if P x % 7 = 3 then 1 else 0) k +
      intFinSum (fun x => if P x % 7 = 4 then 1 else 0) k + intFinSum (fun x => if P x % 7 = 5 then 1 else 0) k +
      intFinSum (fun x => if P x % 7 = 6 then 1 else 0) k = (k : Int) := by
    intro k
    induction k with
    | zero => simp [intFinSum]
    | succ q ihq =>
      simp only [intFinSum]
      have hm : P q % 7 = 0 ∨ P q % 7 = 1 ∨ P q % 7 = 2 ∨ P q % 7 = 3 ∨
                P q % 7 = 4 ∨ P q % 7 = 5 ∨ P q % 7 = 6 := by omega
      match hm with
      | Or.inl h => simp [h]; omega
      | Or.inr (Or.inl h) => simp [h]; omega
      | Or.inr (Or.inr (Or.inl h)) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inl h))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) => simp [h]; omega
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) => simp [h]; omega
  rw [hgen (7 ^ n), Int.natCast_pow]
  rfl

/-- Universal exact variance identity for any phase `P : F_7^n -> F_7`:
    `∑_{r<7} (7 * |P^{-1}(r)| - 7^n)^2 = 14 * galoisNorm (∑_{x < 7^n} ζ_7^{P(x)})`. -/
theorem f7_phase_levelset_variance_eq (n : Nat) (P : Nat → Nat) :
    let q : Nat → Int := fun r => levelCard7 n P r
    let M : Int := (7 ^ n : Int)
    (7 * q 0 - M) * (7 * q 0 - M) + (7 * q 1 - M) * (7 * q 1 - M) + (7 * q 2 - M) * (7 * q 2 - M) +
    (7 * q 3 - M) * (7 * q 3 - M) + (7 * q 4 - M) * (7 * q 4 - M) + (7 * q 5 - M) * (7 * q 5 - M) +
    (7 * q 6 - M) * (7 * q 6 - M) =
      14 * Cyc7.galoisNorm (c7FinSum (fun x => Cyc7.zetaPow (P x)) (7 ^ n)) := by
  dsimp only
  let q : Nat → Int := fun r => levelCard7 n P r
  let M : Int := (7 ^ n : Int)
  have hsum : q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6 = M := levelCard7_sum_total n P
  have hp7 := Cyc7.parseval7_gnorm (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)
  dsimp only at hp7
  rw [← phaseSum7_eq_levelCard n P, hsum] at hp7
  have hid :
      (7 * q 0 - M) * (7 * q 0 - M) + (7 * q 1 - M) * (7 * q 1 - M) + (7 * q 2 - M) * (7 * q 2 - M) +
      (7 * q 3 - M) * (7 * q 3 - M) + (7 * q 4 - M) * (7 * q 4 - M) + (7 * q 5 - M) * (7 * q 5 - M) +
      (7 * q 6 - M) * (7 * q 6 - M) =
      7 * (7 * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 + q 4 * q 4 + q 5 * q 5 + q 6 * q 6) - M * M) := by
    grind
  rw [hid]
  omega

/-- Exact level-set equidistribution variance for every nondegenerate diagonal quadratic on `F_7^n`
    (`6 * 7^{n+1}`). -/
theorem f7_diagQuad_levelset_variance (n : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i % 7 ≠ 0) :
    let q : Nat → Int := fun r => levelCard7 n (diagQuad7 a n) r
    let M : Int := (7 ^ n : Int)
    (7 * q 0 - M) * (7 * q 0 - M) + (7 * q 1 - M) * (7 * q 1 - M) + (7 * q 2 - M) * (7 * q 2 - M) +
    (7 * q 3 - M) * (7 * q 3 - M) + (7 * q 4 - M) * (7 * q 4 - M) + (7 * q 5 - M) * (7 * q 5 - M) +
    (7 * q 6 - M) * (7 * q 6 - M) = 6 * (7 ^ (n + 1) : Int) := by
  dsimp only
  rw [f7_phase_levelset_variance_eq n (diagQuad7 a n)]
  have hgn : Cyc7.galoisNorm (gaussSum7 n a) = 3 * (7 ^ n : Int) := by
    unfold Cyc7.galoisNorm
    rw [f7_diagQuad_gauss_norm a n ha]
    simp [Cyc7.ofInt]
  change 14 * Cyc7.galoisNorm (gaussSum7 n a) = 6 * (7 ^ (n + 1) : Int)
  rw [hgn, Int.pow_succ]
  grind

theorem weylCubic1_orbit_fin :
    ∀ a : Fin 7, a.val ≠ 0 →
      let w := c7FinSum (fun r => Cyc7.zetaPow (a.val * r * r * r)) 7
      w = Cyc7.W1_base ∨ w = Cyc7.galois2 Cyc7.W1_base ∨ w = Cyc7.galois2 (Cyc7.galois2 Cyc7.W1_base) := by
  decide

/-- **MAIN THEOREM 3A (EXPONENTIAL CUBIC WEYL NORM BOUND ON `F_7^n`)**:
    For every nondegenerate diagonal cubic `C_n(x) = ∑_{i<n} c_i x_i^3 mod 7` (`c_i % 7 ≠ 0`):
      `galoisNorm (weylCubicSum7 n c) <= 3 * 26 ^ n`. -/
theorem f7_diagCubic_weyl_norm_bound (c : Nat → Nat) :
    ∀ n, (∀ i, i < n → c i % 7 ≠ 0) →
      Cyc7.galoisNorm (weylCubicSum7 n c) <= 3 * (26 ^ n : Int)
  | 0, _ => by
    simp [weylCubicSum7, c7FinSum, diagCubic7, Cyc7.zetaPow, Cyc7.zero_add,
          Cyc7.galoisNorm, Cyc7.mul, Cyc7.conj, Cyc7.one]
  | n + 1, hc => by
    have ih := f7_diagCubic_weyl_norm_bound c n (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have h7 : 7 ^ (n + 1) = 7 * 7 ^ n := by rw [Nat.pow_succ]; omega
    have hfac : weylCubicSum7 (n + 1) c =
                Cyc7.mul (c7FinSum (fun r => Cyc7.zetaPow ((c n % 7) * r * r * r)) 7) (weylCubicSum7 n c) := by
      unfold weylCubicSum7
      rw [h7, c7FinSum_base7_split]
      have hsp : ∀ r, r < 7 →
          c7FinSum (fun q => Cyc7.zetaPow (diagCubic7 c (n + 1) (r + 7 * q))) (7 ^ n) =
          Cyc7.mul (Cyc7.zetaPow ((c n % 7) * r * r * r)) (c7FinSum (fun q => Cyc7.zetaPow (diagCubic7 c n q)) (7 ^ n)) := by
        intro r hr
        rw [← c7FinSum_mul_left]
        apply c7FinSum_congr (7 ^ n)
        intro q _
        simp only [diagCubic7]
        have hm : (r + 7 * q) % 7 = r := by omega
        have hd : (r + 7 * q) / 7 = q := by omega
        rw [hm, hd, Cyc7.zetaPow_mod, Cyc7.zetaPow_add]
        congr 1
        rw [← Cyc7.zetaPow_mod (c n * r * r * r), ← Cyc7.zetaPow_mod ((c n % 7) * r * r * r)]
        congr 1
        simp [Nat.mul_mod]
      rw [c7FinSum_congr 7 hsp, c7FinSum_mul_right]
    rw [hfac]
    have horb := weylCubic1_orbit_fin ⟨c n % 7, Nat.mod_lt _ (by omega)⟩ (hc n (Nat.lt_succ_self n))
    dsimp only at horb
    have hstep : Cyc7.galoisNorm (Cyc7.mul (c7FinSum (fun r => Cyc7.zetaPow ((c n % 7) * r * r * r)) 7) (weylCubicSum7 n c)) <=
                 26 * Cyc7.galoisNorm (weylCubicSum7 n c) := by
      match horb with
      | Or.inl h1 => rw [h1]; exact Cyc7.weylCubic1_base_contraction _
      | Or.inr (Or.inl h2) => rw [h2]; exact Cyc7.weylCubic1_gal2_contraction _
      | Or.inr (Or.inr h3) => rw [h3]; exact Cyc7.weylCubic1_gal2_sq_contraction _
    have hp : (26 : Int) * (3 * (26 ^ n : Int)) = 3 * (26 ^ (n + 1) : Int) := by
      rw [Int.pow_succ]
      grind
    have hmul := Int.mul_le_mul_of_nonneg_left ih (by omega : (0 : Int) <= 26)
    rw [hp] at hmul
    exact Int.le_trans hstep hmul

/-- **MAIN THEOREM 3B (EXPONENTIAL LEVEL-SET EQUIDISTRIBUTION FOR ALL NONDEGENERATE DIAGONAL CUBICS ON `F_7^n`)**:
    `∑_{r < 7} (7 * |C_n^{-1}(r)| - 7^n)^2 <= 42 * 26^n` (exponential decay `(26/49)^n` per coordinate). -/
theorem f7_diagCubic_levelset_variance (n : Nat) (c : Nat → Nat) (hc : ∀ i, i < n → c i % 7 ≠ 0) :
    let q : Nat → Int := fun r => levelCard7 n (diagCubic7 c n) r
    let M : Int := (7 ^ n : Int)
    (7 * q 0 - M) * (7 * q 0 - M) + (7 * q 1 - M) * (7 * q 1 - M) + (7 * q 2 - M) * (7 * q 2 - M) +
    (7 * q 3 - M) * (7 * q 3 - M) + (7 * q 4 - M) * (7 * q 4 - M) + (7 * q 5 - M) * (7 * q 5 - M) +
    (7 * q 6 - M) * (7 * q 6 - M) <= 42 * (26 ^ n : Int) := by
  dsimp only
  rw [f7_phase_levelset_variance_eq n (diagCubic7 c n)]
  change 14 * Cyc7.galoisNorm (weylCubicSum7 n c) <= 42 * (26 ^ n : Int)
  have hb := f7_diagCubic_weyl_norm_bound c n hc
  omega

/-! ### Part 4: Nonvacuity & Sharp Individual Level-Set Equidistribution Corollaries -/

/-- Nonvacuity witness: the non-degeneracy hypothesis `(∀ i, i < n → c i % 7 ≠ 0)` in
    `f7_diagQuad_gauss_norm`, `f7_diagQuad_levelset_variance`, `f7_diagCubic_weyl_norm_bound`,
    and `f7_diagCubic_levelset_variance` is jointly satisfiable for every dimension `n : Nat`. -/
theorem nonvacuity_diag_nondeg7 (n : Nat) :
    ∃ c : Nat → Nat, ∀ i, i < n → c i % 7 ≠ 0 :=
  ⟨fun _ => 1, fun _ _ => by simp⟩

private theorem zero_sum7_first_sq_le (d0 d1 d2 d3 d4 d5 d6 : Int)
    (hsum : d0 + d1 + d2 + d3 + d4 + d5 + d6 = 0) :
    7 * (d0 * d0) <=
      6 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6) := by
  have s12 := Cyc7.int_sq_nonneg (d1 - d2)
  have s13 := Cyc7.int_sq_nonneg (d1 - d3)
  have s14 := Cyc7.int_sq_nonneg (d1 - d4)
  have s15 := Cyc7.int_sq_nonneg (d1 - d5)
  have s16 := Cyc7.int_sq_nonneg (d1 - d6)
  have s23 := Cyc7.int_sq_nonneg (d2 - d3)
  have s24 := Cyc7.int_sq_nonneg (d2 - d4)
  have s25 := Cyc7.int_sq_nonneg (d2 - d5)
  have s26 := Cyc7.int_sq_nonneg (d2 - d6)
  have s34 := Cyc7.int_sq_nonneg (d3 - d4)
  have s35 := Cyc7.int_sq_nonneg (d3 - d5)
  have s36 := Cyc7.int_sq_nonneg (d3 - d6)
  have s45 := Cyc7.int_sq_nonneg (d4 - d5)
  have s46 := Cyc7.int_sq_nonneg (d4 - d6)
  have s56 := Cyc7.int_sq_nonneg (d5 - d6)
  have hid :
      6 * (d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6) - 7 * (d0 * d0) =
      (d1 - d2) * (d1 - d2) + (d1 - d3) * (d1 - d3) + (d1 - d4) * (d1 - d4) +
      (d1 - d5) * (d1 - d5) + (d1 - d6) * (d1 - d6) + (d2 - d3) * (d2 - d3) +
      (d2 - d4) * (d2 - d4) + (d2 - d5) * (d2 - d5) + (d2 - d6) * (d2 - d6) +
      (d3 - d4) * (d3 - d4) + (d3 - d5) * (d3 - d5) + (d3 - d6) * (d3 - d6) +
      (d4 - d5) * (d4 - d5) + (d4 - d6) * (d4 - d6) + (d5 - d6) * (d5 - d6) := by
    grind
  omega

private theorem zero_sum7_any_sq_le (d : Nat → Int)
    (hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = 0) (r : Nat) (hr : r < 7) :
    7 * (d r * d r) <=
      6 * (d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 + d 4 * d 4 + d 5 * d 5 + d 6 * d 6) := by
  have hm : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  match hm with
  | Or.inl h =>
    subst h
    exact zero_sum7_first_sq_le (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) hsum
  | Or.inr (Or.inl h) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 1) (d 0) (d 2) (d 3) (d 4) (d 5) (d 6) (by omega)
    omega
  | Or.inr (Or.inr (Or.inl h)) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 2) (d 0) (d 1) (d 3) (d 4) (d 5) (d 6) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inl h))) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 3) (d 0) (d 1) (d 2) (d 4) (d 5) (d 6) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 4) (d 0) (d 1) (d 2) (d 3) (d 5) (d 6) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 5) (d 0) (d 1) (d 2) (d 3) (d 4) (d 6) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) =>
    subst h
    have h1 := zero_sum7_first_sq_le (d 6) (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (by omega)
    omega

/-- Supplementary sharp individual level-set bound for every nondegenerate diagonal quadratic
    on `F_7^n`: for every residue `r < 7`, `(7 * |Q^{-1}(r)| - 7^n)^2 <= 36 * 7^n`. -/
theorem f7_diagQuad_levelset_size_bound_sharp (n : Nat) (a : Nat → Nat)
    (ha : ∀ i, i < n → a i % 7 ≠ 0) (r : Nat) (hr : r < 7) :
    let qr := levelCard7 n (diagQuad7 a n) r
    let M : Int := (7 ^ n : Int)
    (7 * qr - M) * (7 * qr - M) <= 36 * (7 ^ n : Int) := by
  dsimp only
  let d : Nat → Int := fun j => 7 * levelCard7 n (diagQuad7 a n) j - (7 ^ n : Int)
  have htot := levelCard7_sum_total n (diagQuad7 a n)
  have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = 0 := by
    dsimp only [d]; omega
  have hsingle := zero_sum7_any_sq_le d hsum r hr
  have hvar := f7_diagQuad_levelset_variance n a ha
  dsimp only at hvar
  have hpow : (7 ^ (n + 1) : Int) = 7 * (7 ^ n : Int) := by
    rw [Int.pow_succ]
    grind
  change d r * d r <= 36 * (7 ^ n : Int)
  change d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 + d 4 * d 4 + d 5 * d 5 + d 6 * d 6 =
         6 * (7 ^ (n + 1) : Int) at hvar
  omega

/-- Equality attainment for `f7_diagQuad_levelset_size_bound_sharp` at `n = 2`, `a = (1, 1)`,
    `r = 0`: `x_0^2 + x_1^2 ≡ 0 (mod 7)` has only `(0, 0)`, giving `(7 * 1 - 49)^2 = 1764 = 36 * 7^2`. -/
theorem f7_diagQuad_levelset_size_bound_sharp_attained :
    let qr := levelCard7 2 (diagQuad7 (fun _ => 1) 2) 0
    (7 * qr - (7 ^ 2 : Int)) * (7 * qr - (7 ^ 2 : Int)) = 36 * (7 ^ 2 : Int) := by
  decide

/-- Supplementary sharp individual level-set bound for every nondegenerate diagonal cubic
    on `F_7^n`: for every residue `r < 7`, `(7 * |C^{-1}(r)| - 7^n)^2 <= 36 * 26^n`. -/
theorem f7_diagCubic_levelset_size_bound_sharp (n : Nat) (c : Nat → Nat)
    (hc : ∀ i, i < n → c i % 7 ≠ 0) (r : Nat) (hr : r < 7) :
    let qr := levelCard7 n (diagCubic7 c n) r
    let M : Int := (7 ^ n : Int)
    (7 * qr - M) * (7 * qr - M) <= 36 * (26 ^ n : Int) := by
  dsimp only
  let d : Nat → Int := fun j => 7 * levelCard7 n (diagCubic7 c n) j - (7 ^ n : Int)
  have htot := levelCard7_sum_total n (diagCubic7 c n)
  have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = 0 := by
    dsimp only [d]; omega
  have hsingle := zero_sum7_any_sq_le d hsum r hr
  have hvar := f7_diagCubic_levelset_variance n c hc
  dsimp only at hvar
  change d r * d r <= 36 * (26 ^ n : Int)
  change d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 + d 4 * d 4 + d 5 * d 5 + d 6 * d 6 <=
         42 * (26 ^ n : Int) at hvar
  omega

end Erdos142.F7CubicLevelSet
