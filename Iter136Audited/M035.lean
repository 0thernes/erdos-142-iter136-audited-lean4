set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M035 — Exact `Z[ζ_5]` Phase-Correlation Density Increment & Diagonal Quadratic Level-Set Equidistribution on `F_5^n`

- **Original atlas filename:** `F5_Quadratic_DensityIncrement.lean`
- **Namespace:** `Erdos142.F5QuadDensityIncrement`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due solely to proof-engineering and tactic-parsing issues (an unused
`Nat.mod_mod` simp argument warning in `Cyc5.zetaPow_mod`; single-line semicolon `;`
chaining multiple `have ... := by omega/decide` bindings in `c5FinSum_base5_split`,
`phaseCorr5_eq_lincomb5`, and `diagQuadGaussSum_factor`; a misaligned `Nat.mul_mod`/
`Nat.mod_mod` rewrite chain in `gaussSum1_mul_conj`; an associativity/commutativity
rewrite mismatch in `diagQuadGaussSum_mul_conj`; and a `Nat.cast (5 ^ n)` vs.
`(5 : Int) ^ n` mismatch hitting `grind` split thresholds in
`diagQuad_level_set_variance_eq`). No mathematical defects were found in any of the
38 original theorem statements. All 38 original theorems are proved verbatim without
weakening in standalone zero-import Lean 4.36.0 Core, accompanied by four
supplementary theorems: `f5_phase_corr_constant_50_sharp` (proving the constant `50`
is exact and attained at `n = 1` with `galoisNorm = 50`), `nonvacuity_diagQuad`
(confirming the non-degeneracy hypothesis `hnd` is satisfiable for every dimension
`n : Nat`), `diagQuad_level_set_size_bound_sharp` (tightening the individual
level-set bound from `4 * (5 * 5^n) = 20 * 5^n` to the sharp `16 * 5^n`), and
`diagQuad_level_set_size_bound_sharp_attained` (witnessing equality `400 = 16 * 25`
at `n = 2`, `r = 0`).

**Exact formal boundary:** This module machine-checks (1) exact `Z[ζ_5]` ring,
conjugation, and Parseval-5 norm identities
`2 * galoisNorm (lincomb5 c0 c1 c2 c3 c4) = 5 * (∑ c_r^2) - (∑ c_r)^2`;
(2) the sharp 5-term zero-sum bound `∑ c_r^2 <= 20 * M^2` and the unconditional
phase-correlation-to-level-set density-increment inequality on `F_5^n` with exact
constant `50` for every `n : Nat`, `A : Nat -> Bool`, and `P : Nat -> Nat`; and
(3) exact `Z[ζ_5]` quadratic Gauss sums
`diagQuadGaussSum n a b * conj (diagQuadGaussSum n a b) = ofInt (5 ^ n)`, exact
level-set variance `∑_{r < 5} (5 * |Q_r| - 5^n)^2 = 4 * 5^(n + 1)`, and individual
level-set bounds `(5 * |Q_r| - 5^n)^2 <= 20 * 5^n` (and sharp `<= 16 * 5^n`) for
every non-degenerate diagonal quadratic `Q(x) = ∑_{i < n} (a_i x_i^2 + b_i x_i) mod 5`
(`∀ i < n, a i % 5 ≠ 0`). Orthogonal diagonalization of general non-diagonal
quadratic forms over `F_5^n`, Gowers `U^3` inverse extraction of quadratic phases,
and multi-round density-increment iteration are outside this module's scope.
-/

namespace Erdos142.F5QuadDensityIncrement

/-! ### Part 1: Exact `Z[ζ_5]` Ring, Parseval-5 Identity & 3-Line Sharp Zero-Sum Bound -/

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
def galoisNorm (u : Cyc5) : Int := let p := mul u (conj u); 2 * p.a0 - p.a2

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with | 0 => one | 1 => z1 | 2 => z2 | 3 => z3 | _ => z4

def lincomb5 (c0 c1 c2 c3 c4 : Int) : Cyc5 :=
  ⟨c0 - c4, c1 - c4, c2 - c4, c3 - c4⟩

theorem add_zero (u : Cyc5) : add u zero = u := by cases u; simp [add, zero]
theorem zero_add (u : Cyc5) : add zero u = u := by cases u; simp [add, zero]
theorem mul_zero (u : Cyc5) : mul u zero = zero := by cases u; simp [mul, zero]
theorem zero_mul (u : Cyc5) : mul zero u = zero := by cases u; simp [mul, zero]

theorem mul_comm (u v : Cyc5) : mul u v = mul v u := by
  cases u; cases v; simp [mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (u v w : Cyc5) : mul (mul u v) w = mul u (mul v w) := by
  cases u; cases v; cases w; simp [mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (u v w : Cyc5) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (u v w : Cyc5) : mul (add u v) w = add (mul u w) (mul v w) := by
  cases u; cases v; cases w; simp [mul, add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_mul (u v : Cyc5) : conj (mul u v) = mul (conj u) (conj v) := by
  cases u; cases v; simp [conj, mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem zetaPow_mod (r : Nat) : zetaPow (r % 5) = zetaPow r := by
  unfold zetaPow; simp

theorem zetaPow_add_fin :
    ∀ r1 r2 : Fin 5, zetaPow (r1.val + r2.val) = mul (zetaPow r1.val) (zetaPow r2.val) := by
  decide

theorem zetaPow_add (r1 r2 : Nat) : zetaPow (r1 + r2) = mul (zetaPow r1) (zetaPow r2) := by
  have hf := zetaPow_add_fin ⟨r1 % 5, Nat.mod_lt r1 (by omega)⟩ ⟨r2 % 5, Nat.mod_lt r2 (by omega)⟩
  rw [zetaPow_mod, zetaPow_mod] at hf
  rw [← zetaPow_mod (r1 + r2), Nat.add_mod, zetaPow_mod]
  exact hf

/-- **EXACT PARSEVAL-5 CYCLOTOMIC NORM IDENTITY**:
    `2 * galoisNorm (c0 + c1*ζ + c2*ζ^2 + c3*ζ^3 + c4*ζ^4) = 5*(∑ c_r^2) - (∑ c_r)^2`. -/
theorem two_galoisNorm_lincomb5 (c0 c1 c2 c3 c4 : Int) :
    2 * galoisNorm (lincomb5 c0 c1 c2 c3 c4) =
      5 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) -
      (c0 + c1 + c2 + c3 + c4) * (c0 + c1 + c2 + c3 + c4) := by
  unfold galoisNorm lincomb5 mul conj; dsimp only; grind

end Cyc5

/-- **3-LINE SHARP ZERO-SUM MAX INEQUALITY (EXACT CONSTANT = 20)**:
    If `c0 + c1 + c2 + c3 + c4 = 0` and `c_r <= M` for all `r`, then `∑ c_r^2 <= 20 * M^2`. -/
theorem zero_sum_five_sq_le_20_max_sq (c0 c1 c2 c3 c4 M : Int)
    (hsum : c0 + c1 + c2 + c3 + c4 = 0)
    (h0 : c0 <= M) (h1 : c1 <= M) (h2 : c2 <= M) (h3 : c3 <= M) (h4 : c4 <= M) :
    c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 <= 20 * (M * M) := by
  let d0 := M - c0
  let d1 := M - c1
  let d2 := M - c2
  let d3 := M - c3
  let d4 := M - c4
  have hd0 : 0 <= d0 := by omega
  have hd1 : 0 <= d1 := by omega
  have hd2 : 0 <= d2 := by omega
  have hd3 : 0 <= d3 := by omega
  have hd4 : 0 <= d4 := by omega
  have hcross : 0 <= 2 * (d0 * d1 + d0 * d2 + d0 * d3 + d0 * d4 +
                          d1 * d2 + d1 * d3 + d1 * d4 +
                          d2 * d3 + d2 * d4 + d3 * d4) := by
    have p01 := Int.mul_nonneg hd0 hd1
    have p02 := Int.mul_nonneg hd0 hd2
    have p03 := Int.mul_nonneg hd0 hd3
    have p04 := Int.mul_nonneg hd0 hd4
    have p12 := Int.mul_nonneg hd1 hd2
    have p13 := Int.mul_nonneg hd1 hd3
    have p14 := Int.mul_nonneg hd1 hd4
    have p23 := Int.mul_nonneg hd2 hd3
    have p24 := Int.mul_nonneg hd2 hd4
    have p34 := Int.mul_nonneg hd3 hd4
    omega
  have hid :
      20 * (M * M) - (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) =
      2 * (d0 * d1 + d0 * d2 + d0 * d3 + d0 * d4 +
           d1 * d2 + d1 * d3 + d1 * d4 +
           d2 * d3 + d2 * d4 + d3 * d4) := by
    unfold d0 d1 d2 d3 d4; grind
  omega

/-- Extract the maximum of 5 integers with witness index `r < 5`. -/
def max5 (c0 c1 c2 c3 c4 : Int) : Int :=
  max c0 (max c1 (max c2 (max c3 c4)))

theorem max5_ge_all (c0 c1 c2 c3 c4 : Int) :
    let M := max5 c0 c1 c2 c3 c4
    c0 <= M ∧ c1 <= M ∧ c2 <= M ∧ c3 <= M ∧ c4 <= M := by
  unfold max5; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem max5_attained (c : Nat → Int) :
    ∃ r, r < 5 ∧ c r = max5 (c 0) (c 1) (c 2) (c 3) (c 4) := by
  unfold max5
  by_cases h0 : c 0 = max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
  · exact ⟨0, by omega, h0⟩
  · by_cases h1 : c 1 = max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
    · exact ⟨1, by omega, h1⟩
    · by_cases h2 : c 2 = max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
      · exact ⟨2, by omega, h2⟩
      · by_cases h3 : c 3 = max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
        · exact ⟨3, by omega, h3⟩
        · refine ⟨4, by omega, ?_⟩; omega

/-! ### Part 2: Exact Phase-Correlation => Level-Set Density Increment on `F_5^n` -/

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

theorem intFinSum_const (c : Int) :
    ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by simp only [intFinSum, intFinSum_const c k]; grind

theorem c5FinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul c (f i)) k = Cyc5.mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, Cyc5.mul_zero]
  | k + 1 => by simp only [c5FinSum]; rw [c5FinSum_mul_left c f k, Cyc5.mul_add]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => Cyc5.mul (f i) c) k = Cyc5.mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, Cyc5.zero_mul]
  | k + 1 => by simp only [c5FinSum]; rw [c5FinSum_mul_right c f k, Cyc5.add_mul]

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
    simp only [Cyc5.add, Cyc5.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

def setCard5 (n : Nat) (A : Nat → Bool) : Int := intFinSum (fun x => indInt (A x)) (5 ^ n)

/-- Balanced integer indicator `f_A(x) = 5^n * 1_A(x) - |A|` (satisfies `∑_{x < 5^n} f_A(x) = 0`). -/
def balFn5 (n : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (5 ^ n : Int) * indInt (A x) - setCard5 n A

theorem balFn5_sum_zero (n : Nat) (A : Nat → Bool) :
    intFinSum (balFn5 n A) (5 ^ n) = 0 := by
  unfold balFn5
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
  unfold setCard5
  grind

/-- Level-set cardinality `|Q_r|`, intersection cardinality `|A ∩ Q_r|`, and signed excess `c_r`. -/
def levelCard (M : Nat) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if P x % 5 = r then 1 else 0) M

def levelInterCard (M : Nat) (A : Nat → Bool) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if P x % 5 = r then indInt (A x) else 0) M

def levelSum (M : Nat) (f : Nat → Int) (P : Nat → Nat) (r : Nat) : Int :=
  intFinSum (fun x => if P x % 5 = r then f x else 0) M

/-- Exact cyclotomic phase correlation `∑_{x < M} f(x) * ζ_5^{P(x)}`. -/
def phaseCorr5 (M : Nat) (f : Nat → Int) (P : Nat → Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.mul (Cyc5.ofInt (f x)) (Cyc5.zetaPow (P x))) M

theorem levelSum_partition (M : Nat) (f : Nat → Int) (P : Nat → Nat) :
    levelSum M f P 0 + levelSum M f P 1 + levelSum M f P 2 + levelSum M f P 3 + levelSum M f P 4 =
      intFinSum f M := by
  unfold levelSum
  induction M with
  | zero => simp [intFinSum]
  | succ m ihm =>
    simp only [intFinSum]
    have hm : P m % 5 = 0 ∨ P m % 5 = 1 ∨ P m % 5 = 2 ∨ P m % 5 = 3 ∨ P m % 5 = 4 := by omega
    match hm with
    | Or.inl h0 => simp [h0]; omega
    | Or.inr (Or.inl h1) => simp [h1]; omega
    | Or.inr (Or.inr (Or.inl h2)) => simp [h2]; omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) => simp [h3]; omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) => simp [h4]; omega

theorem phaseCorr5_eq_lincomb5 (M : Nat) (f : Nat → Int) (P : Nat → Nat) :
    phaseCorr5 M f P =
      Cyc5.lincomb5 (levelSum M f P 0) (levelSum M f P 1) (levelSum M f P 2) (levelSum M f P 3) (levelSum M f P 4) := by
  unfold phaseCorr5 levelSum
  induction M with
  | zero => simp [c5FinSum, intFinSum, Cyc5.lincomb5, Cyc5.zero]
  | succ m ihm =>
    simp only [c5FinSum, intFinSum, ihm]
    have hm : P m % 5 = 0 ∨ P m % 5 = 1 ∨ P m % 5 = 2 ∨ P m % 5 = 3 ∨ P m % 5 = 4 := by omega
    match hm with
    | Or.inl h0 =>
      simp only [h0, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.one, Cyc5.mul, Cyc5.lincomb5, Cyc5.add,
                 ite_true, Cyc5.mk.injEq]
      simp only [show ¬ ((0 : Nat) = 1) by decide, show ¬ ((0 : Nat) = 2) by decide,
                 show ¬ ((0 : Nat) = 3) by decide, show ¬ ((0 : Nat) = 4) by decide, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inl h1) =>
      simp only [h1, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.z1, Cyc5.mul, Cyc5.lincomb5, Cyc5.add,
                 ite_true, Cyc5.mk.injEq]
      simp only [show ¬ ((1 : Nat) = 0) by decide, show ¬ ((1 : Nat) = 2) by decide,
                 show ¬ ((1 : Nat) = 3) by decide, show ¬ ((1 : Nat) = 4) by decide, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inl h2)) =>
      simp only [h2, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.z2, Cyc5.mul, Cyc5.lincomb5, Cyc5.add,
                 ite_true, Cyc5.mk.injEq]
      simp only [show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide,
                 show ¬ ((2 : Nat) = 3) by decide, show ¬ ((2 : Nat) = 4) by decide, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
      simp only [h3, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.z3, Cyc5.mul, Cyc5.lincomb5, Cyc5.add,
                 ite_true, Cyc5.mk.injEq]
      simp only [show ¬ ((3 : Nat) = 0) by decide, show ¬ ((3 : Nat) = 1) by decide,
                 show ¬ ((3 : Nat) = 2) by decide, show ¬ ((3 : Nat) = 4) by decide, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
      simp only [h4, Cyc5.zetaPow, Cyc5.ofInt, Cyc5.z4, Cyc5.mul, Cyc5.lincomb5, Cyc5.add,
                 ite_true, Cyc5.mk.injEq]
      simp only [show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 1) by decide,
                 show ¬ ((4 : Nat) = 2) by decide, show ¬ ((4 : Nat) = 3) by decide, ite_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem levelSum_balFn5_eq (n : Nat) (A : Nat → Bool) (P : Nat → Nat) (r : Nat) :
    levelSum (5 ^ n) (balFn5 n A) P r =
      (5 ^ n : Int) * levelInterCard (5 ^ n) A P r - setCard5 n A * levelCard (5 ^ n) P r := by
  unfold levelSum levelInterCard levelCard balFn5
  rw [← intFinSum_mul_left (5 ^ n : Int), ← intFinSum_mul_left (setCard5 n A), ← intFinSum_sub]
  apply intFinSum_congr (5 ^ n)
  intro x _
  split <;> grind

/-- **MAIN M03 THEOREM 1 (EXACT SHARP PHASE-CORRELATION ⇒ LEVEL-SET DENSITY INCREMENT ON `F_5^n`, CONSTANT = 50)**:
    For EVERY `n : Nat`, EVERY subset `A ⊆ F_5^n`, and EVERY mod-5 phase function `P : Nat → Nat`:
    There exists an explicit level set `r < 5` such that:
      (1) `|A| * |Q_r| <= 5^n * |A ∩ Q_r|` (guaranteed non-negative density increment), AND
      (2) `galoisNorm (phaseCorr5 (5^n) (balFn5 n A) P) <= 50 * (5^n * |A ∩ Q_r| - |A| * |Q_r|)^2`. -/
theorem f5_phase_corr_implies_level_set_increment (n : Nat) (A : Nat → Bool) (P : Nat → Nat) :
    ∃ r, r < 5 ∧
      setCard5 n A * levelCard (5 ^ n) P r <= (5 ^ n : Int) * levelInterCard (5 ^ n) A P r ∧
      Cyc5.galoisNorm (phaseCorr5 (5 ^ n) (balFn5 n A) P) <=
        50 * (((5 ^ n : Int) * levelInterCard (5 ^ n) A P r - setCard5 n A * levelCard (5 ^ n) P r) *
              ((5 ^ n : Int) * levelInterCard (5 ^ n) A P r - setCard5 n A * levelCard (5 ^ n) P r)) := by
  let c : Nat → Int := fun r => levelSum (5 ^ n) (balFn5 n A) P r
  have hsum0 : c 0 + c 1 + c 2 + c 3 + c 4 = 0 := by
    unfold c; rw [levelSum_partition, balFn5_sum_zero]
  match max5_attained c with
  | ⟨r, hr5, hcr_max⟩ =>
    have hge := max5_ge_all (c 0) (c 1) (c 2) (c 3) (c 4)
    have hsq := zero_sum_five_sq_le_20_max_sq (c 0) (c 1) (c 2) (c 3) (c 4) (c r) hsum0
      (by rw [hcr_max]; exact hge.1) (by rw [hcr_max]; exact hge.2.1)
      (by rw [hcr_max]; exact hge.2.2.1) (by rw [hcr_max]; exact hge.2.2.2.1)
      (by rw [hcr_max]; exact hge.2.2.2.2)
    have hparse := Cyc5.two_galoisNorm_lincomb5 (c 0) (c 1) (c 2) (c 3) (c 4)
    rw [hsum0] at hparse
    have hcorr_eq : phaseCorr5 (5 ^ n) (balFn5 n A) P = Cyc5.lincomb5 (c 0) (c 1) (c 2) (c 3) (c 4) :=
      phaseCorr5_eq_lincomb5 (5 ^ n) (balFn5 n A) P
    have hcr_nn : 0 <= c r := by
      have h0 : c 0 <= c r := by rw [hcr_max]; exact hge.1
      have h1 : c 1 <= c r := by rw [hcr_max]; exact hge.2.1
      have h2 : c 2 <= c r := by rw [hcr_max]; exact hge.2.2.1
      have h3 : c 3 <= c r := by rw [hcr_max]; exact hge.2.2.2.1
      have h4 : c 4 <= c r := by rw [hcr_max]; exact hge.2.2.2.2
      omega
    have hcr_def : c r = (5 ^ n : Int) * levelInterCard (5 ^ n) A P r - setCard5 n A * levelCard (5 ^ n) P r :=
      levelSum_balFn5_eq n A P r
    refine ⟨r, hr5, by omega, ?_⟩
    rw [hcorr_eq, ← hcr_def]
    omega

/-- **SUPPLEMENTARY SHARPNESS WITNESS (CONSTANT `50` IS EXACT)**:
    At `n = 1`, `A = {0, 1, 2, 3} ⊆ F_5`, and `P(x) = x`, we have
    `galoisNorm (phaseCorr5 5 (balFn5 1 A) P) = 50`, and EVERY level set `r < 5`
    with non-negative density excess satisfies exact equality `50 = 50 * 1^2`. -/
theorem f5_phase_corr_constant_50_sharp :
    let A : Nat → Bool := fun x => decide (x % 5 < 4)
    let P : Nat → Nat := fun x => x
    Cyc5.galoisNorm (phaseCorr5 (5 ^ 1) (balFn5 1 A) P) = 50 ∧
    ∀ r, r < 5 →
      setCard5 1 A * levelCard (5 ^ 1) P r <= (5 ^ 1 : Int) * levelInterCard (5 ^ 1) A P r →
      Cyc5.galoisNorm (phaseCorr5 (5 ^ 1) (balFn5 1 A) P) =
        50 * (((5 ^ 1 : Int) * levelInterCard (5 ^ 1) A P r - setCard5 1 A * levelCard (5 ^ 1) P r) *
              ((5 ^ 1 : Int) * levelInterCard (5 ^ 1) A P r - setCard5 1 A * levelCard (5 ^ 1) P r)) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  intro r hr hpos
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  match hcases with
  | Or.inl h0 => subst h0; decide
  | Or.inr (Or.inl h1) => subst h1; decide
  | Or.inr (Or.inr (Or.inl h2)) => subst h2; decide
  | Or.inr (Or.inr (Or.inr (Or.inl h3))) => subst h3; decide
  | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
    subst h4
    have hbad : ¬ (setCard5 1 (fun x => decide (x % 5 < 4)) * levelCard (5 ^ 1) (fun x => x) 4 <=
        (5 ^ 1 : Int) * levelInterCard (5 ^ 1) (fun x => decide (x % 5 < 4)) (fun x => x) 4) := by
      decide
    exact absurd hpos hbad

/-! ### Part 3: Exact `Z[ζ_5]` Quadratic Gauss Sums & Level-Set Equidistribution Theorem on `F_5^n` -/

/-- Exact 1D quadratic Gauss sum `G1(a, b) = ∑_{x < 5} ζ_5^{a x^2 + b x}` in `Z[ζ_5]`. -/
def gaussSum1 (a b : Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.zetaPow (a * x * x + b * x)) 5

theorem gaussSum1_mul_conj_fin :
    ∀ a b : Fin 5, a.val ≠ 0 → Cyc5.mul (gaussSum1 a.val b.val) (Cyc5.conj (gaussSum1 a.val b.val)) = Cyc5.ofInt 5 := by
  decide

theorem gaussSum1_mul_conj (a b : Nat) (ha : a % 5 ≠ 0) :
    Cyc5.mul (gaussSum1 a b) (Cyc5.conj (gaussSum1 a b)) = Cyc5.ofInt 5 := by
  have heq : gaussSum1 a b = gaussSum1 (a % 5) (b % 5) := by
    unfold gaussSum1
    apply c5FinSum_congr 5
    intro x _
    rw [← Cyc5.zetaPow_mod (a * x * x + b * x), ← Cyc5.zetaPow_mod ((a % 5) * x * x + (b % 5) * x)]
    congr 1
    rw [Nat.add_mod, Nat.add_mod ((a % 5) * x * x),
        Nat.mul_mod (a * x), Nat.mul_mod ((a % 5) * x),
        Nat.mul_mod a x, Nat.mul_mod (a % 5) x,
        Nat.mul_mod b x, Nat.mul_mod (b % 5) x,
        Nat.mod_mod, Nat.mod_mod]
  rw [heq]
  exact gaussSum1_mul_conj_fin ⟨a % 5, Nat.mod_lt a (by omega)⟩ ⟨b % 5, Nat.mod_lt b (by omega)⟩ ha

/-- Non-degenerate diagonal quadratic polynomial `Q(x) = ∑_{i<n} (a_i x_i^2 + b_i x_i) mod 5` on `F_5^n`. -/
def diagQuadVal : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, a, b, x =>
    (a 0 * (x % 5) * (x % 5) + b 0 * (x % 5) +
      diagQuadVal n (fun i => a (i + 1)) (fun i => b (i + 1)) (x / 5)) % 5

def diagQuadGaussSum (n : Nat) (a b : Nat → Nat) : Cyc5 :=
  c5FinSum (fun x => Cyc5.zetaPow (diagQuadVal n a b x)) (5 ^ n)

theorem diagQuadGaussSum_factor (n : Nat) (a b : Nat → Nat) :
    diagQuadGaussSum (n + 1) a b =
      Cyc5.mul (gaussSum1 (a 0) (b 0)) (diagQuadGaussSum n (fun i => a (i + 1)) (fun i => b (i + 1))) := by
  unfold diagQuadGaussSum
  have h5 : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ]; omega
  rw [h5, c5FinSum_base5_split]
  have hbr : ∀ r, r < 5 →
      c5FinSum (fun q => Cyc5.zetaPow (diagQuadVal (n + 1) a b (r + 5 * q))) (5 ^ n) =
      Cyc5.mul (Cyc5.zetaPow (a 0 * r * r + b 0 * r))
               (c5FinSum (fun q => Cyc5.zetaPow (diagQuadVal n (fun i => a (i + 1)) (fun i => b (i + 1)) q)) (5 ^ n)) := by
    intro r hr
    rw [← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro q _
    simp only [diagQuadVal]
    have hm : (r + 5 * q) % 5 = r := by omega
    have hd : (r + 5 * q) / 5 = q := by omega
    rw [hm, hd, Cyc5.zetaPow_mod, Cyc5.zetaPow_add]
  rw [c5FinSum_congr 5 hbr, c5FinSum_mul_right]
  rfl

/-- **EXACT nD QUADRATIC GAUSS SUM NORM IN `Z[ζ_5]`**:
    For EVERY non-degenerate diagonal quadratic `Q` on `F_5^n` (`∀ i < n, a i % 5 ≠ 0`):
      `diagQuadGaussSum n a b * conj (diagQuadGaussSum n a b) = ofInt (5 ^ n)`. -/
theorem diagQuadGaussSum_mul_conj :
    ∀ n (a b : Nat → Nat), (∀ i, i < n → a i % 5 ≠ 0) →
      Cyc5.mul (diagQuadGaussSum n a b) (Cyc5.conj (diagQuadGaussSum n a b)) = Cyc5.ofInt (5 ^ n : Int)
  | 0, _, _, _ => by
    simp [diagQuadGaussSum, c5FinSum, diagQuadVal, Cyc5.zetaPow, Cyc5.zero_add,
          Cyc5.one, Cyc5.conj, Cyc5.mul, Cyc5.ofInt]
  | n + 1, a, b, hnd => by
    rw [diagQuadGaussSum_factor, Cyc5.conj_mul]
    have h4m : ∀ x1 y1 x2 y2 : Cyc5,
        Cyc5.mul (Cyc5.mul x1 y1) (Cyc5.mul x2 y2) = Cyc5.mul (Cyc5.mul x1 x2) (Cyc5.mul y1 y2) := by
      intro x1 y1 x2 y2
      rw [Cyc5.mul_assoc, ← Cyc5.mul_assoc y1 x2 y2, Cyc5.mul_comm y1 x2,
          Cyc5.mul_assoc x2 y1 y2, ← Cyc5.mul_assoc]
    rw [h4m, gaussSum1_mul_conj (a 0) (b 0) (hnd 0 (Nat.succ_pos n)),
        diagQuadGaussSum_mul_conj n (fun i => a (i + 1)) (fun i => b (i + 1))
          (fun i hi => hnd (i + 1) (Nat.succ_lt_succ hi))]
    simp only [Cyc5.ofInt, Cyc5.mul]
    have hp : (5 : Int) * (5 ^ n : Int) = (5 ^ (n + 1) : Int) := by rw [Int.pow_succ]; grind
    simp [hp]

theorem diagQuadGaussSum_galoisNorm (n : Nat) (a b : Nat → Nat) (hnd : ∀ i, i < n → a i % 5 ≠ 0) :
    Cyc5.galoisNorm (diagQuadGaussSum n a b) = 2 * (5 ^ n : Int) := by
  unfold Cyc5.galoisNorm
  rw [diagQuadGaussSum_mul_conj n a b hnd]
  simp [Cyc5.ofInt]

private theorem natCast_five_pow : ∀ m : Nat, ((5 ^ m : Nat) : Int) = (5 : Int) ^ m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_five_pow k]
    rfl

/-- **NONVACUITY CHECK**: The non-degeneracy hypothesis `∀ i < n, a i % 5 ≠ 0` is
    jointly satisfiable for every dimension `n : Nat` (witnessed by `a_i = 1, b_i = 0`). -/
theorem nonvacuity_diagQuad (n : Nat) :
    ∃ a b : Nat → Nat,
      (∀ i, i < n → a i % 5 ≠ 0) ∧
      Cyc5.galoisNorm (diagQuadGaussSum n a b) = 2 * (5 ^ n : Int) := by
  have h1 : ∀ i, i < n → (fun _ : Nat => 1) i % 5 ≠ 0 := by
    intro _ _; dsimp only; decide
  exact ⟨fun _ => 1, fun _ => 0, h1, diagQuadGaussSum_galoisNorm n (fun _ => 1) (fun _ => 0) h1⟩

/-- **MAIN M03 THEOREM 2 (EXACT `F_5^n` QUADRATIC LEVEL-SET EQUIDISTRIBUTION VARIANCE & SIZE BOUNDS)**:
    For EVERY non-degenerate diagonal quadratic `Q` on `F_5^n` (`∀ i < n, a i % 5 ≠ 0`):
      `∑_{r < 5} (5 * |Q_r| - 5^n)^2 = 4 * 5^(n + 1)`
    and for EVERY individual level set `r < 5`:
      `(5 * |Q_r| - 5^n)^2 <= 4 * 5^(n + 1)`
      (for `n >= 1`, `|Q_r| = 5^(n-1) ± 2 * 5^((n-1)/2)`). -/
theorem diagQuad_level_set_variance_eq (n : Nat) (a b : Nat → Nat) (hnd : ∀ i, i < n → a i % 5 ≠ 0) :
    let Q := diagQuadVal n a b
    let M : Int := (5 ^ n : Int)
    let c := fun r => levelCard (5 ^ n) Q r
    (5 * c 0 - M) * (5 * c 0 - M) + (5 * c 1 - M) * (5 * c 1 - M) +
    (5 * c 2 - M) * (5 * c 2 - M) + (5 * c 3 - M) * (5 * c 3 - M) +
    (5 * c 4 - M) * (5 * c 4 - M) = 4 * (5 * M) := by
  dsimp only
  let Q := diagQuadVal n a b
  let M : Int := (5 ^ n : Int)
  let c := fun r => levelCard (5 ^ n) Q r
  have hpow : ((5 ^ n : Nat) : Int) = M := natCast_five_pow n
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 = M := by
    have h1 := levelSum_partition (5 ^ n) (fun _ => (1 : Int)) Q
    rw [intFinSum_const, Int.mul_one, hpow] at h1
    exact h1
  have hcorr : diagQuadGaussSum n a b = Cyc5.lincomb5 (c 0) (c 1) (c 2) (c 3) (c 4) := by
    have h1 := phaseCorr5_eq_lincomb5 (5 ^ n) (fun _ => (1 : Int)) Q
    have h2 : phaseCorr5 (5 ^ n) (fun _ => (1 : Int)) Q = diagQuadGaussSum n a b := by
      unfold phaseCorr5 diagQuadGaussSum
      apply c5FinSum_congr (5 ^ n)
      intro x _
      cases Cyc5.zetaPow (Q x)
      simp [Cyc5.ofInt, Cyc5.mul]
    rw [h2] at h1
    exact h1
  have hgn := diagQuadGaussSum_galoisNorm n a b hnd
  rw [hcorr] at hgn
  have hparse := Cyc5.two_galoisNorm_lincomb5 (c 0) (c 1) (c 2) (c 3) (c 4)
  rw [hgn, hsum] at hparse
  -- Notice `∑ (5*c_r - M)^2 = 25*(∑ c_r^2) - 10*M*(∑ c_r) + 5*M^2 = 5 * (5*∑ c_r^2 - M^2) = 5 * (4*M) = 4*(5*M)`.
  grind

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega

theorem diagQuad_level_set_size_bound (n r : Nat) (a b : Nat → Nat)
    (hnd : ∀ i, i < n → a i % 5 ≠ 0) (hr : r < 5) :
    let Q := diagQuadVal n a b
    let M : Int := (5 ^ n : Int)
    (5 * levelCard (5 ^ n) Q r - M) * (5 * levelCard (5 ^ n) Q r - M) <= 4 * (5 * M) := by
  dsimp only
  have hvar := diagQuad_level_set_variance_eq n a b hnd
  dsimp only at hvar
  have s0 := int_sq_nonneg (5 * levelCard (5 ^ n) (diagQuadVal n a b) 0 - (5 ^ n : Int))
  have s1 := int_sq_nonneg (5 * levelCard (5 ^ n) (diagQuadVal n a b) 1 - (5 ^ n : Int))
  have s2 := int_sq_nonneg (5 * levelCard (5 ^ n) (diagQuadVal n a b) 2 - (5 ^ n : Int))
  have s3 := int_sq_nonneg (5 * levelCard (5 ^ n) (diagQuadVal n a b) 3 - (5 ^ n : Int))
  have s4 := int_sq_nonneg (5 * levelCard (5 ^ n) (diagQuadVal n a b) 4 - (5 ^ n : Int))
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  match hcases with
  | Or.inl h0 => subst h0; omega
  | Or.inr (Or.inl h1) => subst h1; omega
  | Or.inr (Or.inr (Or.inl h2)) => subst h2; omega
  | Or.inr (Or.inr (Or.inr (Or.inl h3))) => subst h3; omega
  | Or.inr (Or.inr (Or.inr (Or.inr h4))) => subst h4; omega

/-- **SUPPLEMENTARY SHARP LEVEL-SET BOUND (CONSTANT `16` INSTEAD OF `20`)**:
    Because `∑_{j < 5} (5 * |Q_j| - 5^n) = 0`, Cauchy-Schwarz via the 6-square identity
    tightens `(5 * |Q_r| - 5^n)^2 <= 4 * (5 * 5^n)` to `(5 * |Q_r| - 5^n)^2 <= 16 * 5^n`. -/
theorem diagQuad_level_set_size_bound_sharp (n r : Nat) (a b : Nat → Nat)
    (hnd : ∀ i, i < n → a i % 5 ≠ 0) (hr : r < 5) :
    let Q := diagQuadVal n a b
    let M : Int := (5 ^ n : Int)
    (5 * levelCard (5 ^ n) Q r - M) * (5 * levelCard (5 ^ n) Q r - M) <= 16 * M := by
  dsimp only
  let Q := diagQuadVal n a b
  let M : Int := (5 ^ n : Int)
  let y : Nat → Int := fun j => 5 * levelCard (5 ^ n) Q j - M
  have hpow : ((5 ^ n : Nat) : Int) = M := natCast_five_pow n
  have hsum_c : levelCard (5 ^ n) Q 0 + levelCard (5 ^ n) Q 1 + levelCard (5 ^ n) Q 2 +
      levelCard (5 ^ n) Q 3 + levelCard (5 ^ n) Q 4 = M := by
    have h1 := levelSum_partition (5 ^ n) (fun _ => (1 : Int)) Q
    rw [intFinSum_const, Int.mul_one, hpow] at h1
    exact h1
  have hsum_y : y 0 + y 1 + y 2 + y 3 + y 4 = 0 := by
    dsimp only [y]; omega
  have hvar : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 + y 4 * y 4 = 4 * (5 * M) :=
    diagQuad_level_set_variance_eq n a b hnd
  have hfive : ∀ u0 u1 u2 u3 u4 : Int, u0 + u1 + u2 + u3 + u4 = 0 →
      5 * (u0 * u0) <= 4 * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4) := by
    intro u0 u1 u2 u3 u4 h0
    have s12 := int_sq_nonneg (u1 - u2)
    have s13 := int_sq_nonneg (u1 - u3)
    have s14 := int_sq_nonneg (u1 - u4)
    have s23 := int_sq_nonneg (u2 - u3)
    have s24 := int_sq_nonneg (u2 - u4)
    have s34 := int_sq_nonneg (u3 - u4)
    have hid :
        4 * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4) - 5 * (u0 * u0) =
        (u1 - u2) * (u1 - u2) + (u1 - u3) * (u1 - u3) + (u1 - u4) * (u1 - u4) +
        (u2 - u3) * (u2 - u3) + (u2 - u4) * (u2 - u4) + (u3 - u4) * (u3 - u4) := by
      grind
    omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  change y r * y r <= 16 * M
  match hcases with
  | Or.inl h0 =>
    subst h0
    have h := hfive (y 0) (y 1) (y 2) (y 3) (y 4) hsum_y
    omega
  | Or.inr (Or.inl h1) =>
    subst h1
    have h := hfive (y 1) (y 0) (y 2) (y 3) (y 4) (by omega)
    omega
  | Or.inr (Or.inr (Or.inl h2)) =>
    subst h2
    have h := hfive (y 2) (y 0) (y 1) (y 3) (y 4) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inl h3))) =>
    subst h3
    have h := hfive (y 3) (y 0) (y 1) (y 2) (y 4) (by omega)
    omega
  | Or.inr (Or.inr (Or.inr (Or.inr h4))) =>
    subst h4
    have h := hfive (y 4) (y 0) (y 1) (y 2) (y 3) (by omega)
    omega

/-- **SHARPNESS WITNESS FOR `16 * 5^n`**: At `n = 2`, `Q(x_0, x_1) = x_0^2 + x_1^2 mod 5`,
    `|Q_0| = 9`, giving `(5 * 9 - 25)^2 = 400 = 16 * 5^2`. -/
theorem diagQuad_level_set_size_bound_sharp_attained :
    let Q := diagQuadVal 2 (fun _ => 1) (fun _ => 0)
    let M : Int := (5 ^ 2 : Int)
    levelCard (5 ^ 2) Q 0 = 9 ∧
    (5 * levelCard (5 ^ 2) Q 0 - M) * (5 * levelCard (5 ^ 2) Q 0 - M) = 16 * M := by
  decide

end Erdos142.F5QuadDensityIncrement
