set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M118 — Exact 2D `Z[ζ_5]` Bogolyubov Subspace Core on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_2D_Bogolyubov_SymplecticSubspaceCore.lean`
- **Namespace:** `Erdos142.M03_2D_Bogolyubov`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to semicolon-separated fields in `structure Cyc5`, `intFinSum_swap`
base-case unfolding, one-line `have ... := by ...; tactic` syntax parses in
`intFinSum_indicator` and `int_sq_nonneg`, incomplete `f5Add` unfolding in
`f5Add_zero_right` and `f5Add_assoc`, a redundant trailing `simp` in
`f5Add_neg_self`, and a Mathlib-only `push_cast` call in `f5_char_orthog_trace`.
No mathematical defects were found in any of the 56 original theorem statements.
All 56 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core, accompanied by three supplementary theorems
(`m03_2d_bogolyubov_r4_pos`, `m03_2d_transpose_annihilator_closed`, and
`nonvacuity_m03_2d_bogolyubov`) establishing positive 4-fold representation counts
under the Bogolyubov density threshold, transpose-closure of the large-spectrum
annihilator for symmetric sets, and a concrete non-subspace transpose-symmetric
non-vacuity witness on `F_5^1 × F_5^1` with `|A| = 15`, `η = 100`, nontrivial
spectrum `|Spec_100(A)| = 5`, and nonzero annihilator element `(1, 4)`.

**Exact formal boundary:** This module machine-checks in exact integer and
`Z[ζ_5]` trace arithmetic: (1) `F_5^n` additive/dot-product algebra, cyclotomic
ring `Cyc5` trace-norm non-negativity (`gnorm_nonneg`), Galois norm-square
inequality (`cyc5_gnorm_sq_lb`), the exact self-conjugate root-of-unity lower
bound (`cyc5_selfconj_bogolyubov_1line_lb`), and `F_5^n` character orthogonality
(`f5_char_orthog_trace`); (2) exact 2D Parseval and large-spectrum cardinality
bound (`f5_2d_parseval_and_large_spectrum`); (3) the exact 2D 4-fold
sum-difference Fourier identity (`f5_2d_fourfold_sumdiff_fourier_identity`);
(4) the quadratic-codimension 2D Bogolyubov subspace lower bound
`2 * |A|^4 - η * 5^{2n} * |A| <= 2 * 5^{2n} * r4_2D n A x y` for every
`(x, y) ∈ Ann(Spec_η(A))` (`m03_2d_bogolyubov_subspace_inclusion`); and
(5) transpose symmetry of `dft2D`, `spec2D`, and `Ann(Spec_η(A))`
(`m03_2d_transpose_symmetric_annihilator`). This formalizes the classical
Fourier-analytic Bogolyubov subspace lemma on `F_5^n × F_5^n` (not Sanders'
quasi-polynomial Bogolyubov–Ruzsa theorem or bilinear Bogolyubov machinery) and
does not resolve Erdős Problem #142.
-/

namespace Erdos142.M03_2D_Bogolyubov

/-! ### Part 1: Finite Sums over `Int`, `F_5^n` Group/Dot Arithmetic & `Z[ζ_5]` Ring -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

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

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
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
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [f5Add]
    simp at hx
    omega
  | n + 1, x, hx => by
    unfold f5Add
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    have hm1 : f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
      change ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
      change ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : f5Add (n + 1) y z % 5 = (y % 5 + z % 5) % 5 := by
      change ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : f5Add (n + 1) y z / 5 = f5Add n (y / 5) (z / 5) := by
      change ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    conv => lhs; unfold f5Add
    conv => rhs; unfold f5Add
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    unfold f5Add f5Neg
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have hlt := Nat.mod_lt x (by omega : 0 < 5)
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by
      match h : x % 5 with
      | 0 | 1 | 2 | 3 | 4 => simp
      | _ + 5 => omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Dot
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    unfold f5Dot f5Add
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod,
        Nat.mod_mod (f5Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 5 * (x % 5) + _) % 5), Nat.mod_mod,
        Nat.mod_mod (g % 5 * (y % 5) + _), ← Nat.add_mod]
    congr 1
    grind

theorem f5Dot_add_left (n g1 g2 x : Nat) :
    f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_neg_swap : ∀ m a b, f5Dot m (f5Neg m a) b = f5Dot m a (f5Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    unfold f5Dot f5Neg
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, f5Dot_neg_swap q]
    have ha := Nat.mod_lt a (by omega : 0 < 5)
    have hb := Nat.mod_lt b (by omega : 0 < 5)
    have h2 : ((5 - a % 5) % 5 * (b % 5)) % 5 = ((a % 5) * ((5 - b % 5) % 5)) % 5 := by
      match hA : a % 5, hB : b % 5 with
      | 0, _ | _, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp
      | _ + 5, _ => omega
      | _, _ + 5 => omega
    rw [Nat.add_mod, h2, ← Nat.add_mod]

theorem f5Dot_neg_left (n g x : Nat) : (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self]
  have hz : ∀ m y, f5Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; unfold f5Dot; simp [ih]
  rw [hz]

theorem f5Dot_zero_left : ∀ m y, f5Dot m 0 y = 0
  | 0, _ => rfl
  | q + 1, y => by unfold f5Dot; simp [f5Dot_zero_left q]

private theorem f5Sub_lt (n x y : Nat) : f5Sub n x y < 5 ^ n := f5Add_lt n x (f5Neg n y)

private theorem f5Dot_lt (n x y : Nat) : f5Dot n x y < 5 := by
  cases n with
  | zero => simp [f5Dot]
  | succ m => unfold f5Dot; exact Nat.mod_lt _ (by omega)

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩
def cAdd (a b : Cyc5) : Cyc5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def cScale (k : Int) (a : Cyc5) : Cyc5 := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩
def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩
def cSigma2 (a : Cyc5) : Cyc5 := ⟨a.c0, a.c3, a.c1, a.c4, a.c2⟩
def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c4 + a.c4 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩
def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4
def gnorm (a : Cyc5) : Int := cTrace (cMul a (cConj a))
def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 1⟩
def cycFinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => cZero
  | k + 1 => cAdd (cycFinSum f k) (f k)

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by
  cases a; simp [cAdd, cZero]

theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by
  cases a; cases b; simp [cTrace, cAdd]; omega

theorem cTrace_zero : cTrace cZero = 0 := rfl

theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by
  cases a; simp [cTrace, cScale]; grind

theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  cases a; cases b; simp [cConj, cAdd]

theorem cConj_zero : cConj cZero = cZero := rfl

theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by
  cases a; simp [cConj, cScale]

theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by
  cases a; cases b; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a; cases b; cases c; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem cConj_mul (a b : Cyc5) : cConj (cMul a b) = cMul (cConj a) (cConj b) := by
  cases a; cases b; simp [cConj, cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem cConj_cMul_self (u : Cyc5) : cConj (cMul u (cConj u)) = cMul u (cConj u) := by
  cases u; simp only [cConj, cMul, Cyc5.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem cMul_zetaPow_zero_left (a : Cyc5) : cMul (zetaPow 0) a = a := by
  cases a; simp [zetaPow, cMul]

private theorem cMul_zetaPow_zero_right (a : Cyc5) : cMul a (zetaPow 0) = a := by
  cases a; simp [zetaPow, cMul]

theorem gnorm_nonneg (a : Cyc5) : 0 <= gnorm a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    have hid : gnorm ⟨a0, a1, a2, a3, a4⟩ =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) + (a0 - a4) * (a0 - a4) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) := by
      simp [gnorm, cTrace, cMul, cConj]; grind
    rw [hid]
    have h01 := int_sq_nonneg (a0 - a1)
    have h02 := int_sq_nonneg (a0 - a2)
    have h03 := int_sq_nonneg (a0 - a3)
    have h04 := int_sq_nonneg (a0 - a4)
    have h12 := int_sq_nonneg (a1 - a2)
    have h13 := int_sq_nonneg (a1 - a3)
    have h14 := int_sq_nonneg (a1 - a4)
    have h23 := int_sq_nonneg (a2 - a3)
    have h24 := int_sq_nonneg (a2 - a4)
    have h34 := int_sq_nonneg (a3 - a4)
    omega

theorem cyc5_gnorm_sq_lb (u : Cyc5) : 2 * gnorm (cMul u (cConj u)) <= gnorm u * gnorm u := by
  have hnn := gnorm_nonneg (cMul u (cSigma2 u))
  have hid : gnorm u * gnorm u - 2 * gnorm (cMul u (cConj u)) = 2 * gnorm (cMul u (cSigma2 u)) := by
    cases u; simp [gnorm, cTrace, cMul, cConj, cSigma2]; grind
  omega

private theorem cyc5_selfconj_eq (v : Cyc5) (hv : cConj v = v) (r : Nat) :
    2 * (gnorm v + cTrace (cMul (cMul v v) (zetaPow r))) =
    gnorm (cMul v (cAdd (zetaPow 0) (zetaPow r))) := by
  cases v with
  | mk a0 a1 a2 a3 a4 =>
    have hv14 : a4 = a1 := congrArg Cyc5.c1 hv
    have hv23 : a3 = a2 := congrArg Cyc5.c2 hv
    subst hv14
    subst hv23
    unfold zetaPow
    have hr := Nat.mod_lt r (by omega : 0 < 5)
    match h : r % 5 with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [gnorm, cTrace, cMul, cConj, cAdd]
      grind
    | _ + 5 => omega

/-- **MAIN THEOREM 1 (1-LINE EXACT `Z[ζ_5]` BOGOLYUBOV ROOT-OF-UNITY LOWER BOUND)**:
    For EVERY `u : Cyc5` (`v := cMul u (cConj u)`) and EVERY `r : Nat`:
      `2 * (gnorm v + cTrace (cMul (cMul v v) (zetaPow r))) = gnorm (cMul v (cAdd (zetaPow 0) (zetaPow r))) >= 0`!
    Hence **`- gnorm v <= cTrace (cMul (cMul v v) (zetaPow r))`**! -/
theorem cyc5_selfconj_bogolyubov_1line_lb (u : Cyc5) (r : Nat) :
    let v := cMul u (cConj u)
    2 * (gnorm v + cTrace (cMul (cMul v v) (zetaPow r))) = gnorm (cMul v (cAdd (zetaPow 0) (zetaPow r))) ∧
    - gnorm v <= cTrace (cMul (cMul v v) (zetaPow r)) := by
  intro v
  have hid : 2 * (gnorm v + cTrace (cMul (cMul v v) (zetaPow r))) =
             gnorm (cMul v (cAdd (zetaPow 0) (zetaPow r))) :=
    cyc5_selfconj_eq v (cConj_cMul_self u) r
  have hnn := gnorm_nonneg (cMul v (cAdd (zetaPow 0) (zetaPow r)))
  exact ⟨hid, by omega⟩

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  have hb := Nat.mod_lt b (by omega : 0 < 5)
  rw [Nat.add_mod a b 5]
  match ha' : a % 5, hb' : b % 5 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp [cMul]
  | _ + 5, _ => omega
  | _, _ + 5 => omega

theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  match ha' : a % 5 with
  | 0 | 1 | 2 | 3 | 4 => simp [cConj]
  | _ + 5 => omega

theorem zetaPow_dot_neg (n g x : Nat) :
    cConj (zetaPow (f5Dot n g x)) = zetaPow (f5Dot n (f5Neg n g) x) := by
  rw [cConj_zetaPow]
  unfold zetaPow
  have h0 := f5Dot_neg_left n g x
  have hlt1 : f5Dot n (f5Neg n g) x < 5 := f5Dot_lt n (f5Neg n g) x
  have hlt2 : f5Dot n g x < 5 := f5Dot_lt n g x
  have heq : (5 - f5Dot n g x % 5) % 5 = f5Dot n (f5Neg n g) x % 5 := by
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    omega
  rw [heq]

theorem cycFinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycFinSum]
    rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cycFinSum_add (f g : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_add f g k]
    cases cycFinSum f k; cases cycFinSum g k; cases f k; cases g k
    simp [cAdd]; omega

private theorem cycFinSum_zero : ∀ k, cycFinSum (fun _ => cZero) k = cZero
  | 0 => rfl
  | k + 1 => by simp [cycFinSum, cycFinSum_zero k, cAdd_zero_left]

theorem cycFinSum_swap (F : Nat → Nat → Cyc5) :
    ∀ m k, cycFinSum (fun i => cycFinSum (fun j => F i j) k) m =
           cycFinSum (fun j => cycFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [cycFinSum]
    rw [cycFinSum_zero]
  | m + 1, k => by
    simp only [cycFinSum]
    rw [cycFinSum_swap F m k, cycFinSum_add (fun j => cycFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem cycFinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul c (f i)) k = cMul c (cycFinSum f k)
  | 0 => by simp [cycFinSum, cMul_zero_right]
  | k + 1 => by simp only [cycFinSum]; rw [cycFinSum_mul_left c f k, cMul_add_left]

theorem cycFinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul (f i) c) k = cMul (cycFinSum f k) c
  | 0 => by simp [cycFinSum, cMul_zero_left]
  | k + 1 => by simp only [cycFinSum]; rw [cycFinSum_mul_right c f k, cMul_add_right]

theorem cycFinSum_conj (f : Nat → Cyc5) :
    ∀ k, cConj (cycFinSum f k) = cycFinSum (fun i => cConj (f i)) k
  | 0 => by simp [cycFinSum, cConj_zero]
  | k + 1 => by simp only [cycFinSum]; rw [cConj_add, cycFinSum_conj f k]

theorem cycFinSum_trace (f : Nat → Cyc5) :
    ∀ k, cTrace (cycFinSum f k) = intFinSum (fun i => cTrace (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, cTrace_zero]
  | k + 1 => by simp only [cycFinSum, intFinSum]; rw [cTrace_add, cycFinSum_trace f k]

theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd, cZero]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) =
        cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero => cases cycFinSum f (5 * m); simp [cycFinSum, cAdd, cZero]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [cycFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        cases cycFinSum f (5 * m)
        cases cycFinSum (fun r => f (r + 5 * m)) r
        cases f (5 * m + r)
        simp [cAdd]
        omega
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n → cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
           if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by
    simp at ha
    subst ha
    simp [cycFinSum, f5Dot, zetaPow, cAdd_zero_left]
    cases u
    simp [cMul, cTrace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split]
    have hfact : ∀ r, r < 5 → cycFinSum (fun q => zetaPow (f5Dot (n + 1) a (r + 5 * q))) (5 ^ n) =
        cMul (zetaPow ((a % 5) * r)) (cycFinSum (fun q => zetaPow (f5Dot n (a / 5) q)) (5 ^ n)) := by
      intro r hr
      rw [← cycFinSum_mul_left]
      apply cycFinSum_congr (5 ^ n)
      intro q _
      change zetaPow (((a % 5) * ((r + 5 * q) % 5) + f5Dot n (a / 5) ((r + 5 * q) / 5)) % 5) =
             cMul (zetaPow (a % 5 * r)) (zetaPow (f5Dot n (a / 5) q))
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
    rw [ih]
    have h1d : ∀ d : Fin 5, cTrace (cMul u (cycFinSum (fun r => zetaPow (d.val * r)) 5)) =
        if d.val = 0 then 5 * cTrace u else 0 := by
      intro d
      match d with
      | ⟨0, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨1, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨2, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨3, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨4, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
    have h1d' := h1d ⟨a % 5, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 5
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢
      have hpow : ((5 * 5 ^ n : Nat) : Int) = 5 * ((5 ^ n : Nat) : Int) := by
        rw [Int.natCast_mul]
        rfl
      rw [h1d', hpow]
      grind
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-! ### Part 2: 2D `Z[ζ_5]` DFT, Parseval, 4-Fold Sum-Diff Identity & THEOREMS 2–5! -/

def ind2D (A : Nat → Nat → Bool) (h g : Nat) : Int := if A h g then 1 else 0

def card2D (n : Nat) (A : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => ind2D A h g) (5 ^ n)) (5 ^ n)

def dft2D (n : Nat) (A : Nat → Nat → Bool) (a b : Nat) : Cyc5 :=
  cycFinSum (fun h => cycFinSum (fun g => cScale (ind2D A h g) (zetaPow (f5Dot n a h + f5Dot n b g))) (5 ^ n)) (5 ^ n)

def spec2D (n : Nat) (A : Nat → Nat → Bool) (η : Int) (a b : Nat) : Bool :=
  decide (η < gnorm (dft2D n A a b))

def r4_2D (n : Nat) (A : Nat → Nat → Bool) (x y : Nat) : Int :=
  intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
    intFinSum (fun h3 => intFinSum (fun g3 =>
      ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 *
      ind2D A (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) (f5Sub n (f5Add n g1 g2) (f5Add n g3 y)))
      (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)

private theorem zetaPow_eq_of_mod_eq {p q : Nat} (h : p % 5 = q % 5) : zetaPow p = zetaPow q := by
  unfold zetaPow; rw [h]

private theorem f5Dot_four_sub (n p q r s t u : Nat) :
    (f5Dot n p q + f5Dot n p r + f5Dot n (f5Neg n p) s + f5Dot n (f5Neg n p) t + f5Dot n (f5Neg n p) u) % 5 =
    f5Dot n (f5Sub n (f5Sub n (f5Add n q r) (f5Add n s u)) t) p := by
  rw [f5Dot_comm n _ p]
  unfold f5Sub
  rw [f5Dot_add_right, f5Dot_add_right, f5Dot_add_right, ← f5Dot_neg_swap n p (f5Add n s u),
      f5Dot_add_right, ← f5Dot_neg_swap n p t]
  omega

private theorem cConj_zetaPow_add (p q : Nat) :
    cConj (zetaPow (p + q)) = cMul (cConj (zetaPow p)) (cConj (zetaPow q)) := by
  rw [← zetaPow_mul, cConj_mul]

private theorem cMul_four_interchange (p q r t : Cyc5) :
    cMul (cMul p q) (cMul r t) = cMul (cMul p r) (cMul q t) := by
  rw [cMul_assoc, ← cMul_assoc q r t, cMul_comm q r, cMul_assoc r q t, ← cMul_assoc]

private theorem f5Sub_eq_zero_iff (n u v : Nat) (hu : u < 5 ^ n) (hv : v < 5 ^ n) :
    f5Sub n u v = 0 ↔ v = u := by
  constructor
  · intro h0
    have hcan := f5Sub_add_cancel n u v hu
    rw [h0, f5Add_comm, f5Add_zero_right n v hv] at hcan
    exact hcan
  · intro he
    rw [he]
    exact f5Sub_self n u

private theorem intFinSum_indicator2D (g : Nat → Nat → Int) (x0 y0 M : Nat) (hx0 : x0 < M) (hy0 : y0 < M) :
    intFinSum (fun i => intFinSum (fun j => if i = x0 ∧ j = y0 then g i j else 0) M) M = g x0 y0 := by
  have c1 : ∀ i, intFinSum (fun j => if i = x0 ∧ j = y0 then g i j else 0) M =
      if i = x0 then g i y0 else 0 := by
    intro i
    by_cases hi : i = x0
    · subst hi
      have heq : intFinSum (fun j => if i = i ∧ j = y0 then g i j else 0) M =
                 intFinSum (fun j => if j = y0 then g i j else 0) M :=
        intFinSum_congr M (fun j _ => by simp)
      rw [heq, intFinSum_indicator (fun j => g i j) y0 M hy0]
      simp
    · have heq : intFinSum (fun j => if i = x0 ∧ j = y0 then g i j else 0) M =
                 intFinSum (fun _ => (0 : Int)) M :=
        intFinSum_congr M (fun j _ => by simp [hi])
      rw [heq, intFinSum_zero]
      simp [hi]
  rw [intFinSum_congr M (fun i _ => c1 i), intFinSum_indicator (fun i => g i y0) x0 M hx0]

/-- **MAIN THEOREM 2 (EXACT 2D `Z[ζ_5]` PARSEVAL & LARGE-SPECTRUM BOUND)**:
    `∑_{a, b < 5^n} gnorm (dft2D n A a b) = 4 * 5^{2n} * card2D n A` AND
    `card2D n (spec2D n A η) * η <= 4 * 5^{2n} * card2D n A`! -/
theorem f5_2d_parseval_and_large_spectrum (n : Nat) (A : Nat → Nat → Bool) (η : Int) (hη_nn : 0 <= η) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    intFinSum (fun a => intFinSum (fun b => gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) = 4 * N2 * card2D n A ∧
    card2D n (spec2D n A η) * η <= 4 * N2 * card2D n A := by
  have _ := hη_nn
  intro N2
  have hparseval : intFinSum (fun a => intFinSum (fun b => gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) =
      4 * N2 * card2D n A := by
    have hpt : ∀ a b, gnorm (dft2D n A a b) =
        intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
          (ind2D A h1 g1 * ind2D A h2 g2) *
          cTrace (cMul (zetaPow (f5Dot n (f5Sub n h1 h2) a)) (zetaPow (f5Dot n (f5Sub n g1 g2) b))))
          (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro a b
      unfold gnorm dft2D
      rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n); intro h1 _
      rw [← cycFinSum_mul_right, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n); intro g1 _
      rw [← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n); intro h2 _
      rw [cycFinSum_conj, ← cycFinSum_mul_left, cycFinSum_trace]
      apply intFinSum_congr (5 ^ n); intro g2 _
      rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
      have hz : cMul (zetaPow (f5Dot n a h1 + f5Dot n b g1)) (cConj (zetaPow (f5Dot n a h2 + f5Dot n b g2))) =
                cMul (zetaPow (f5Dot n (f5Sub n h1 h2) a)) (zetaPow (f5Dot n (f5Sub n g1 g2) b)) := by
        rw [← zetaPow_mul (f5Dot n a h1), cConj_zetaPow_add, zetaPow_dot_neg, zetaPow_dot_neg]
        rw [cMul_four_interchange, zetaPow_mul, zetaPow_mul]
        congr 1
        · unfold zetaPow
          rw [f5Dot_neg_swap, ← f5Dot_add_right, f5Dot_comm]
          unfold f5Sub
          rw [Nat.mod_eq_of_lt (f5Dot_lt n _ a)]
        · unfold zetaPow
          rw [f5Dot_neg_swap, ← f5Dot_add_right, f5Dot_comm]
          unfold f5Sub
          rw [Nat.mod_eq_of_lt (f5Dot_lt n _ b)]
      rw [hz]
      grind
    rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hpt a b))]
    have hsw4 : ∀ (F : Nat → Nat → Nat → Nat → Nat → Int),
        intFinSum (fun u => intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 =>
          intFinSum (fun g2 => F u h1 g1 h2 g2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
        intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
          intFinSum (fun u => F u h1 g1 h2 g2) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
      intro F
      rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h1 _
      rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro g1 _
      rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h2 _
      rw [intFinSum_swap]
    rw [intFinSum_congr (5 ^ n) (fun a _ => hsw4 _), hsw4]
    have hinner : ∀ h1 g1 h2 g2, h1 < 5 ^ n → g1 < 5 ^ n → h2 < 5 ^ n → g2 < 5 ^ n →
        intFinSum (fun a => intFinSum (fun b => (ind2D A h1 g1 * ind2D A h2 g2) *
          cTrace (cMul (zetaPow (f5Dot n (f5Sub n h1 h2) a)) (zetaPow (f5Dot n (f5Sub n g1 g2) b)))) (5 ^ n)) (5 ^ n) =
        if h2 = h1 ∧ g2 = g1 then 4 * N2 * ind2D A h1 g1 else 0 := by
      intro h1 g1 h2 g2 hh1 hg1 hh2 hg2
      have h1_sum : ∀ a, intFinSum (fun b => (ind2D A h1 g1 * ind2D A h2 g2) *
          cTrace (cMul (zetaPow (f5Dot n (f5Sub n h1 h2) a)) (zetaPow (f5Dot n (f5Sub n g1 g2) b)))) (5 ^ n) =
          if g2 = g1 then ((5 ^ n : Nat) : Int) * ((ind2D A h1 g1 * ind2D A h2 g2) *
            cTrace (zetaPow (f5Dot n (f5Sub n h1 h2) a))) else 0 := by
        intro a
        rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left, f5_char_orthog_trace _ n _ (f5Sub_lt n _ _)]
        have hiff := f5Sub_eq_zero_iff n g1 g2 hg1 hg2
        by_cases he : g2 = g1
        · subst he; simp only [hiff.mpr rfl, ite_true]; grind
        · have hne : f5Sub n g1 g2 ≠ 0 := fun h0 => he (hiff.mp h0); simp [he, hne]
      rw [intFinSum_congr (5 ^ n) (fun a _ => h1_sum a)]
      by_cases hg : g2 = g1
      · subst hg
        simp only [ite_true, and_true]
        rw [intFinSum_mul_left, intFinSum_mul_left, ← cycFinSum_trace]
        have hid0 : cTrace (cycFinSum (fun a => zetaPow (f5Dot n (f5Sub n h1 h2) a)) (5 ^ n)) =
                    cTrace (cMul (zetaPow 0) (cycFinSum (fun a => zetaPow (f5Dot n (f5Sub n h1 h2) a)) (5 ^ n))) := by
          rw [cMul_zetaPow_zero_left]
        rw [hid0, f5_char_orthog_trace (zetaPow 0) n _ (f5Sub_lt n _ _)]
        have htr0 : cTrace (zetaPow 0) = 4 := rfl
        have hiff := f5Sub_eq_zero_iff n h1 h2 hh1 hh2
        rw [htr0]
        by_cases hh : h2 = h1
        · subst hh; simp only [hiff.mpr rfl, ite_true]; unfold ind2D N2; cases A h2 g2 <;> simp <;> grind
        · have hne : f5Sub n h1 h2 ≠ 0 := fun h0 => hh (hiff.mp h0); simp [hh, hne]
      · simp [hg, intFinSum_zero]
    rw [intFinSum_congr (5 ^ n) (fun h1 hh1 => intFinSum_congr (5 ^ n) (fun g1 hg1 =>
        intFinSum_congr (5 ^ n) (fun h2 hh2 => intFinSum_congr (5 ^ n) (fun g2 hg2 =>
          hinner h1 g1 h2 g2 hh1 hg1 hh2 hg2))))]
    have hcol : ∀ h1 g1, h1 < 5 ^ n → g1 < 5 ^ n →
        intFinSum (fun h2 => intFinSum (fun g2 =>
          if h2 = h1 ∧ g2 = g1 then 4 * N2 * ind2D A h1 g1 else 0) (5 ^ n)) (5 ^ n) =
        4 * N2 * ind2D A h1 g1 := fun h1 g1 hh1 hg1 =>
      intFinSum_indicator2D (fun _ _ => 4 * N2 * ind2D A h1 g1) h1 g1 (5 ^ n) hh1 hg1
    rw [intFinSum_congr (5 ^ n) (fun h1 hh1 => intFinSum_congr (5 ^ n) (fun g1 hg1 => hcol h1 g1 hh1 hg1))]
    rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_mul_left (4 * N2) _ (5 ^ n)), intFinSum_mul_left]
    rfl
  refine ⟨hparseval, ?_⟩
  rw [← hparseval]
  unfold card2D ind2D spec2D
  rw [← intFinSum_mul_right]
  apply intFinSum_mono (5 ^ n); intro a _
  rw [← intFinSum_mul_right]
  apply intFinSum_mono (5 ^ n); intro b _
  by_cases hlt : η < gnorm (dft2D n A a b)
  · simp only [decide_eq_true hlt, ite_true, Int.one_mul]; omega
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, Int.zero_mul]; exact gnorm_nonneg _

/-- **MAIN THEOREM 3 (EXACT 2D 4-FOLD SUM-DIFFERENCE FOURIER IDENTITY OVER `Z[ζ_5]`)**:
    For EVERY `n : Nat`, `A : Nat → Nat → Bool`, and EVERY `(x, y) ∈ F_5^n × F_5^n`:
      `4 * 5^{2n} * r4_2D n A x y = ∑_{a, b < 5^n} cTrace (v(a, b)^2 * conj (ζ_5^{a·x + b·y}))`! -/
theorem f5_2d_fourfold_sumdiff_fourier_identity (n : Nat) (A : Nat → Nat → Bool) (x y : Nat)
    (hx : x < 5 ^ n) (hy : y < 5 ^ n) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    4 * N2 * r4_2D n A x y =
    intFinSum (fun a => intFinSum (fun b =>
      let v := cMul (dft2D n A a b) (cConj (dft2D n A a b))
      cTrace (cMul (cMul v v) (cConj (zetaPow (f5Dot n a x + f5Dot n b y))))) (5 ^ n)) (5 ^ n) := by
  have _ := hx
  have _ := hy
  intro N2
  have hpt : ∀ a b,
      cTrace (cMul (cMul (cMul (dft2D n A a b) (cConj (dft2D n A a b)))
                         (cMul (dft2D n A a b) (cConj (dft2D n A a b))))
                   (cConj (zetaPow (f5Dot n a x + f5Dot n b y)))) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
      intFinSum (fun h3 => intFinSum (fun g3 => intFinSum (fun h4 => intFinSum (fun g4 =>
        (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) *
        cTrace (cMul (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) h4) a))
                     (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n g1 g2) (f5Add n g3 y)) g4) b))))
        (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro a b
    let U := dft2D n A a b
    have hre : cMul (cMul U (cConj U)) (cMul U (cConj U)) =
               cMul (cMul U U) (cMul (cConj U) (cConj U)) :=
      cMul_four_interchange U (cConj U) U (cConj U)
    rw [hre]
    unfold U dft2D
    rw [cycFinSum_conj]
    rw [← cycFinSum_mul_right, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro h1 _
    rw [← cycFinSum_mul_right, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro g1 _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro h2 _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro g2 _
    rw [← cycFinSum_mul_right, ← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro h3 _
    rw [cycFinSum_conj, ← cycFinSum_mul_right, ← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro g3 _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro h4 _
    rw [cycFinSum_conj, ← cycFinSum_mul_left, ← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro g4 _
    simp only [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale]
    have hz : cMul (cMul (cMul (zetaPow (f5Dot n a h1 + f5Dot n b g1)) (zetaPow (f5Dot n a h2 + f5Dot n b g2)))
                         (cMul (cConj (zetaPow (f5Dot n a h3 + f5Dot n b g3))) (cConj (zetaPow (f5Dot n a h4 + f5Dot n b g4)))))
                   (cConj (zetaPow (f5Dot n a x + f5Dot n b y))) =
              cMul (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) h4) a))
                   (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n g1 g2) (f5Add n g3 y)) g4) b)) := by
      rw [cConj_zetaPow_add (f5Dot n a h3), cConj_zetaPow_add (f5Dot n a h4), cConj_zetaPow_add (f5Dot n a x),
          zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_dot_neg, zetaPow_dot_neg]
      simp only [zetaPow_mul]
      apply zetaPow_eq_of_mod_eq
      rw [← f5Dot_four_sub n a h1 h2 h3 h4 x, ← f5Dot_four_sub n b g1 g2 g3 g4 y]
      omega
    rw [hz]
    grind
  rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hpt a b))]
  have hsw8 : ∀ (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int),
      intFinSum (fun u => intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
        intFinSum (fun h3 => intFinSum (fun g3 => intFinSum (fun h4 => intFinSum (fun g4 => F u h1 g1 h2 g2 h3 g3 h4 g4)
        (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h1 => intFinSum (fun g1 => intFinSum (fun h2 => intFinSum (fun g2 =>
        intFinSum (fun h3 => intFinSum (fun g3 => intFinSum (fun h4 => intFinSum (fun g4 =>
        intFinSum (fun u => F u h1 g1 h2 g2 h3 g3 h4 g4)
        (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro F
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h1 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro g1 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h2 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro g2 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h3 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro g3 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro h4 _
    rw [intFinSum_swap]
  rw [intFinSum_congr (5 ^ n) (fun a _ => hsw8 _), hsw8]
  have hinner : ∀ h1 g1 h2 g2 h3 g3 h4 g4, h4 < 5 ^ n → g4 < 5 ^ n →
      intFinSum (fun a => intFinSum (fun b =>
        (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) *
        cTrace (cMul (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) h4) a))
                     (zetaPow (f5Dot n (f5Sub n (f5Sub n (f5Add n g1 g2) (f5Add n g3 y)) g4) b)))) (5 ^ n)) (5 ^ n) =
      if h4 = f5Sub n (f5Add n h1 h2) (f5Add n h3 x) ∧ g4 = f5Sub n (f5Add n g1 g2) (f5Add n g3 y)
      then 4 * N2 * (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) else 0 := by
    intro h1 g1 h2 g2 h3 g3 h4 g4 hh4 hg4
    let H := f5Sub n (f5Add n h1 h2) (f5Add n h3 x)
    let G := f5Sub n (f5Add n g1 g2) (f5Add n g3 y)
    change intFinSum (fun a => intFinSum (fun b =>
        (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) *
        cTrace (cMul (zetaPow (f5Dot n (f5Sub n H h4) a)) (zetaPow (f5Dot n (f5Sub n G g4) b)))) (5 ^ n)) (5 ^ n) =
      if h4 = H ∧ g4 = G then 4 * N2 * (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) else 0
    have hH_lt : H < 5 ^ n := f5Add_lt n _ _
    have hG_lt : G < 5 ^ n := f5Add_lt n _ _
    have h1_sum : ∀ a, intFinSum (fun b => (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) *
        cTrace (cMul (zetaPow (f5Dot n (f5Sub n H h4) a)) (zetaPow (f5Dot n (f5Sub n G g4) b)))) (5 ^ n) =
        if g4 = G then ((5 ^ n : Nat) : Int) * ((ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) *
          cTrace (zetaPow (f5Dot n (f5Sub n H h4) a))) else 0 := by
      intro a
      rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left, f5_char_orthog_trace _ n _ (f5Sub_lt n _ _)]
      have hiff := f5Sub_eq_zero_iff n G g4 hG_lt hg4
      by_cases he : g4 = G
      · subst he; simp only [hiff.mpr rfl, ite_true]; grind
      · have hne : f5Sub n G g4 ≠ 0 := fun h0 => he (hiff.mp h0); simp [he, hne]
    rw [intFinSum_congr (5 ^ n) (fun a _ => h1_sum a)]
    by_cases hg : g4 = G
    · subst hg
      simp only [ite_true]
      rw [intFinSum_mul_left, intFinSum_mul_left, ← cycFinSum_trace]
      have hid0 : cTrace (cycFinSum (fun a => zetaPow (f5Dot n (f5Sub n H h4) a)) (5 ^ n)) =
                  cTrace (cMul (zetaPow 0) (cycFinSum (fun a => zetaPow (f5Dot n (f5Sub n H h4) a)) (5 ^ n))) := by
        rw [cMul_zetaPow_zero_left]
      rw [hid0, f5_char_orthog_trace (zetaPow 0) n _ (f5Sub_lt n _ _)]
      have htr0 : cTrace (zetaPow 0) = 4 := rfl
      have hiff := f5Sub_eq_zero_iff n H h4 hH_lt hh4
      rw [htr0]
      by_cases hh : h4 = H
      · subst hh; simp only [hiff.mpr rfl, ite_true, and_self]; unfold N2; grind
      · have hne : f5Sub n H h4 ≠ 0 := fun h0 => hh (hiff.mp h0); simp [hh, hne]
    · simp [hg, intFinSum_zero]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun g1 _ =>
      intFinSum_congr (5 ^ n) (fun h2 _ => intFinSum_congr (5 ^ n) (fun g2 _ =>
      intFinSum_congr (5 ^ n) (fun h3 _ => intFinSum_congr (5 ^ n) (fun g3 _ =>
      intFinSum_congr (5 ^ n) (fun h4 hh4 => intFinSum_congr (5 ^ n) (fun g4 hg4 =>
        hinner h1 g1 h2 g2 h3 g3 h4 g4 hh4 hg4))))))))]
  have hcol4 : ∀ h1 g1 h2 g2 h3 g3,
      intFinSum (fun h4 => intFinSum (fun g4 =>
        if h4 = f5Sub n (f5Add n h1 h2) (f5Add n h3 x) ∧ g4 = f5Sub n (f5Add n g1 g2) (f5Add n g3 y)
        then 4 * N2 * (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4) else 0) (5 ^ n)) (5 ^ n) =
      4 * N2 * (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 *
        ind2D A (f5Sub n (f5Add n h1 h2) (f5Add n h3 x)) (f5Sub n (f5Add n g1 g2) (f5Add n g3 y))) :=
    fun h1 g1 h2 g2 h3 g3 =>
      intFinSum_indicator2D
        (fun h4 g4 => 4 * N2 * (ind2D A h1 g1 * ind2D A h2 g2 * ind2D A h3 g3 * ind2D A h4 g4))
        (f5Sub n (f5Add n h1 h2) (f5Add n h3 x))
        (f5Sub n (f5Add n g1 g2) (f5Add n g3 y))
        (5 ^ n) (f5Sub_lt n _ _) (f5Sub_lt n _ _)
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => intFinSum_congr (5 ^ n) (fun g1 _ =>
      intFinSum_congr (5 ^ n) (fun h2 _ => intFinSum_congr (5 ^ n) (fun g2 _ =>
      intFinSum_congr (5 ^ n) (fun h3 _ => intFinSum_congr (5 ^ n) (fun g3 _ =>
        hcol4 h1 g1 h2 g2 h3 g3))))))]
  rw [intFinSum_congr (5 ^ n) (fun h1 _ => by
      rw [intFinSum_congr (5 ^ n) (fun g1 _ => by
        rw [intFinSum_congr (5 ^ n) (fun h2 _ => by
          rw [intFinSum_congr (5 ^ n) (fun g2 _ => by
            rw [intFinSum_congr (5 ^ n) (fun h3 _ => intFinSum_mul_left (4 * N2) _ (5 ^ n)),
                intFinSum_mul_left]), intFinSum_mul_left]), intFinSum_mul_left]), intFinSum_mul_left]),
      intFinSum_mul_left]
  rfl

/-- **MAIN THEOREM 4 (SHARP 2D BOGOLYUBOV SUBSPACE THEOREM ON `F_5^n × F_5^n`)**:
    For EVERY `(x, y) ∈ Ann(Spec_η(A))` (`∀ a b < 5^n, spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0`):
      **`2 * |A|^4 - η * 5^{2n} * |A| <= 2 * 5^{2n} * r4_2D n A x y`**! -/
theorem m03_2d_bogolyubov_subspace_inclusion (n : Nat) (A : Nat → Nat → Bool) (η : Int) (hη_nn : 0 <= η)
    (x y : Nat) (hx : x < 5 ^ n) (hy : y < 5 ^ n)
    (hann : ∀ a b, a < 5 ^ n → b < 5 ^ n → spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0) :
    let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
    let C := card2D n A
    2 * ((C * C) * (C * C)) - η * N2 * C <= 2 * N2 * r4_2D n A x y := by
  intro N2 C
  have h4 := f5_2d_fourfold_sumdiff_fourier_identity n A x y hx hy
  dsimp only at h4
  have hp := (f5_2d_parseval_and_large_spectrum n A η hη_nn).1
  have h00_val : let v0 := cMul (dft2D n A 0 0) (cConj (dft2D n A 0 0))
      cTrace (cMul (cMul v0 v0) (cConj (zetaPow (f5Dot n 0 x + f5Dot n 0 y)))) = 4 * ((C * C) * (C * C)) := by
    have hd0 : dft2D n A 0 0 = cScale C (zetaPow 0) := by
      unfold dft2D C card2D
      have hsc_sum : ∀ (f : Nat → Int) k,
          cycFinSum (fun i => cScale (f i) (zetaPow 0)) k = cScale (intFinSum f k) (zetaPow 0) := by
        intro f k
        induction k with
        | zero => simp [cycFinSum, intFinSum, cScale, cZero]
        | succ r ih =>
          simp only [cycFinSum, intFinSum]
          rw [ih]
          simp [cAdd, cScale, zetaPow]
      rw [cycFinSum_congr (5 ^ n) (fun h _ => by
        rw [cycFinSum_congr (5 ^ n) (fun g _ => by rw [f5Dot_zero_left, f5Dot_zero_left]), hsc_sum]), hsc_sum]
    rw [hd0, f5Dot_zero_left, f5Dot_zero_left]
    simp [cScale, cConj, cMul, cTrace, zetaPow]
  have hpt_lb : ∀ a b, a < 5 ^ n → b < 5 ^ n →
      (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b) <=
      2 * cTrace (cMul (cMul (cMul (dft2D n A a b) (cConj (dft2D n A a b)))
                             (cMul (dft2D n A a b) (cConj (dft2D n A a b))))
                       (cConj (zetaPow (f5Dot n a x + f5Dot n b y)))) := by
    intro a b ha hb
    by_cases h00 : a = 0 ∧ b = 0
    · rw [h00.1, h00.2]
      simp only [and_self, ite_true]
      rw [h00_val]
      have hnonneg := Int.mul_nonneg hη_nn (gnorm_nonneg (dft2D n A 0 0))
      omega
    · simp only [h00, ite_false, Int.zero_sub]
      let u := dft2D n A a b
      let v := cMul u (cConj u)
      change -(η * gnorm u) <= 2 * cTrace (cMul (cMul v v) (cConj (zetaPow (f5Dot n a x + f5Dot n b y))))
      by_cases hsp : spec2D n A η a b = true
      · have hz0 := hann a b ha hb hsp
        have hcz : cConj (zetaPow (f5Dot n a x + f5Dot n b y)) = zetaPow 0 := by
          rw [cConj_zetaPow]; unfold zetaPow; rw [hz0]
        rw [hcz]
        have hv2 : cTrace (cMul (cMul v v) (zetaPow 0)) = gnorm v := by
          have hcv : cConj v = v := cConj_cMul_self u
          have hmul1 : cMul (cMul v v) (zetaPow 0) = cMul v (cConj v) := by
            rw [hcv, cMul_zetaPow_zero_right]
          unfold gnorm
          rw [hmul1]
        rw [hv2]
        have h1 := gnorm_nonneg v
        have h2 := Int.mul_nonneg hη_nn (gnorm_nonneg u)
        omega
      · have hle_η : gnorm u <= η := by
          unfold spec2D at hsp
          change ¬decide (η < gnorm u) = true at hsp
          simp only [decide_eq_true_eq] at hsp
          omega
        have h1line : - gnorm v <= cTrace (cMul (cMul v v) (cConj (zetaPow (f5Dot n a x + f5Dot n b y)))) := by
          have h := (cyc5_selfconj_bogolyubov_1line_lb u (5 - (f5Dot n a x + f5Dot n b y) % 5)).2
          rw [← cConj_zetaPow] at h
          exact h
        have hsand : 2 * gnorm v <= gnorm u * gnorm u := cyc5_gnorm_sq_lb u
        have hprod := Int.mul_le_mul_of_nonneg_right hle_η (gnorm_nonneg u)
        omega
  have hsum := intFinSum_mono (5 ^ n) (fun a ha => intFinSum_mono (5 ^ n) (fun b hb => hpt_lb a b ha hb))
  have hL_eval : intFinSum (fun a => intFinSum (fun b =>
        (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) =
      8 * ((C * C) * (C * C)) - 4 * η * N2 * C := by
    have hsplit : intFinSum (fun a => intFinSum (fun b =>
          (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) + (-(η * gnorm (dft2D n A a b)))) (5 ^ n)) (5 ^ n) =
        intFinSum (fun a => intFinSum (fun b => if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) (5 ^ n)) (5 ^ n) +
        (-η) * intFinSum (fun a => intFinSum (fun b => gnorm (dft2D n A a b)) (5 ^ n)) (5 ^ n) := by
      rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_add _ _ (5 ^ n)), intFinSum_add]
      congr 1
      rw [intFinSum_congr (5 ^ n) (fun a _ => by
        rw [intFinSum_congr (5 ^ n) (fun b _ => by
              exact (Int.neg_mul η (gnorm (dft2D n A a b))).symm :
              ∀ b, b < 5 ^ n → -(η * gnorm (dft2D n A a b)) = (-η) * gnorm (dft2D n A a b)),
            intFinSum_mul_left]), intFinSum_mul_left]
    have h00_sum : intFinSum (fun a => intFinSum (fun b =>
          if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) (5 ^ n)) (5 ^ n) =
        8 * ((C * C) * (C * C)) :=
      intFinSum_indicator2D (fun _ _ => 8 * ((C * C) * (C * C))) 0 0 (5 ^ n)
        (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hsub_re : ∀ a b, (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) - η * gnorm (dft2D n A a b) =
        (if a = 0 ∧ b = 0 then 8 * ((C * C) * (C * C)) else 0) + (-(η * gnorm (dft2D n A a b))) := fun _ _ => by omega
    rw [intFinSum_congr (5 ^ n) (fun a _ => intFinSum_congr (5 ^ n) (fun b _ => hsub_re a b)), hsplit, h00_sum, hp]
    grind
  rw [hL_eval, intFinSum_congr (5 ^ n) (fun a _ => intFinSum_mul_left 2 _ (5 ^ n)), intFinSum_mul_left, ← h4] at hsum
  have hre1 : 8 * ((C * C) * (C * C)) - 4 * η * N2 * C = 4 * (2 * ((C * C) * (C * C)) - η * N2 * C) := by grind
  have hre2 : 2 * (4 * N2 * r4_2D n A x y) = 4 * (2 * N2 * r4_2D n A x y) := by grind
  change 8 * ((C * C) * (C * C)) - 4 * η * N2 * C <= 2 * (4 * N2 * r4_2D n A x y) at hsum
  rw [hre1, hre2] at hsum
  omega

/-- **MAIN THEOREM 5 (EXACT SYMPLECTIC-TRANSPOSE SYMMETRY OF `dft2D` & `Spec_η`)**:
    If `A` is transpose-symmetric (`∀ h g < 5^n, A h g = A g h`), then
    `dft2D n A a b = dft2D n A b a` AND `spec2D n A η a b = spec2D n A η b a`! -/
theorem m03_2d_transpose_symmetric_annihilator (n : Nat) (A : Nat → Nat → Bool) (η : Int)
    (hsym : ∀ h g, h < 5 ^ n → g < 5 ^ n → A h g = A g h) (a b : Nat) :
    dft2D n A a b = dft2D n A b a ∧ spec2D n A η a b = spec2D n A η b a := by
  have hd : dft2D n A a b = dft2D n A b a := by
    unfold dft2D
    rw [cycFinSum_swap]
    apply cycFinSum_congr (5 ^ n); intro g hg
    apply cycFinSum_congr (5 ^ n); intro h hh
    unfold ind2D
    rw [hsym h g hh hg, Nat.add_comm (f5Dot n a h) (f5Dot n b g)]
  exact ⟨hd, by unfold spec2D; rw [hd]⟩

/-! ### Part 3: Supplementary Positivity, Annihilator Symmetry & Non-Vacuity Witnesses -/

/-- Whenever `0 < |A|` and `η * 5^{2n} < 2 * |A|^3`, every `(x, y) ∈ Ann(Spec_η(A))`
    has strictly positive 4-fold sum-difference representation count `r4_2D n A x y > 0`. -/
theorem m03_2d_bogolyubov_r4_pos (n : Nat) (A : Nat → Nat → Bool) (η : Int) (hη_nn : 0 <= η)
    (x y : Nat) (hx : x < 5 ^ n) (hy : y < 5 ^ n)
    (hann : ∀ a b, a < 5 ^ n → b < 5 ^ n → spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0)
    (hC_pos : 0 < card2D n A)
    (hthresh : η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)) < 2 * (card2D n A * card2D n A * card2D n A)) :
    0 < r4_2D n A x y := by
  have hbog := m03_2d_bogolyubov_subspace_inclusion n A η hη_nn x y hx hy hann
  dsimp only at hbog
  let N2 : Int := ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int)
  let C : Int := card2D n A
  have h5pos : 0 < ((5 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hN2pos : 0 < N2 := Int.mul_pos h5pos h5pos
  have hdiff_pos : 0 < 2 * (C * C * C) - η * N2 := by
    change 0 < 2 * (card2D n A * card2D n A * card2D n A) - η * (((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int))
    omega
  have hlhs_pos : 0 < C * (2 * (C * C * C) - η * N2) := Int.mul_pos hC_pos hdiff_pos
  have hlhs_eq : C * (2 * (C * C * C) - η * N2) = 2 * ((C * C) * (C * C)) - η * N2 * C := by grind
  rw [hlhs_eq] at hlhs_pos
  by_cases hr : 0 < r4_2D n A x y
  · exact hr
  · exfalso
    have hr_le : r4_2D n A x y <= 0 := by omega
    have hmul_le : (2 * N2) * r4_2D n A x y <= 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hr_le
    change 2 * ((C * C) * (C * C)) - η * N2 * C <= 2 * N2 * r4_2D n A x y at hbog
    omega

/-- If `A` is transpose-symmetric, then `Ann(Spec_η(A))` is closed under swapping `(x, y) ↦ (y, x)`. -/
theorem m03_2d_transpose_annihilator_closed (n : Nat) (A : Nat → Nat → Bool) (η : Int)
    (hsym : ∀ h g, h < 5 ^ n → g < 5 ^ n → A h g = A g h)
    (x y : Nat)
    (hann : ∀ a b, a < 5 ^ n → b < 5 ^ n → spec2D n A η a b = true → (f5Dot n a x + f5Dot n b y) % 5 = 0) :
    ∀ a b, a < 5 ^ n → b < 5 ^ n → spec2D n A η a b = true → (f5Dot n a y + f5Dot n b x) % 5 = 0 := by
  intro a b ha hb hsp
  have hsym_sp := (m03_2d_transpose_symmetric_annihilator n A η hsym a b).2
  rw [hsym_sp] at hsp
  have hba := hann b a hb ha hsp
  rw [Nat.add_comm] at hba
  exact hba

/-- Concrete non-vacuity witness on `F_5^1 × F_5^1`: the transpose-symmetric non-subspace
    `A(h, g) := ((h + g) % 5 < 3)` has `|A| = 15`, `|Spec_100(A)| = 5` (all diagonal
    frequencies `(a, a)`), contains the nonzero annihilator element `(1, 4)` (and its
    transpose `(4, 1)`), and satisfies `63750 <= 50 * r4_2D 1 A 1 4`, hence `1275 <= r4_2D 1 A 1 4`. -/
theorem nonvacuity_m03_2d_bogolyubov :
    let A : Nat → Nat → Bool := fun h g => decide ((h + g) % 5 < 3)
    (∀ h g, h < 5 ^ 1 → g < 5 ^ 1 → A h g = A g h) ∧
    card2D 1 A = 15 ∧
    card2D 1 (spec2D 1 A 100) = 5 ∧
    (∀ a b, a < 5 ^ 1 → b < 5 ^ 1 → spec2D 1 A 100 a b = true → (f5Dot 1 a 1 + f5Dot 1 b 4) % 5 = 0) ∧
    1275 <= r4_2D 1 A 1 4 ∧
    0 < r4_2D 1 A 4 1 := by
  intro A
  have hsym : ∀ h g, h < 5 ^ 1 → g < 5 ^ 1 → A h g = A g h := by
    intro h g _ _
    simp only [A, Nat.add_comm]
  have hcard : card2D 1 A = 15 := by decide
  have hspec_card : card2D 1 (spec2D 1 A 100) = 5 := by decide
  have hann : ∀ a b, a < 5 ^ 1 → b < 5 ^ 1 → spec2D 1 A 100 a b = true →
      (f5Dot 1 a 1 + f5Dot 1 b 4) % 5 = 0 := by
    intro a b ha hb hsp
    have hha : a < 5 := ha
    have hhb : b < 5 := hb
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => decide
    | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
      exact absurd hsp (by decide)
    | _ + 5, _ => omega
    | _, _ + 5 => omega
  have hbog := m03_2d_bogolyubov_subspace_inclusion 1 A 100 (by omega) 1 4 (by omega) (by omega) hann
  dsimp only at hbog
  rw [hcard] at hbog
  have h14 : 1275 <= r4_2D 1 A 1 4 := by
    have hpow : ((5 ^ 1 : Nat) : Int) = 5 := rfl
    rw [hpow] at hbog
    omega
  have hann_tr := m03_2d_transpose_annihilator_closed 1 A 100 hsym 1 4 hann
  have h41 : 0 < r4_2D 1 A 4 1 := by
    apply m03_2d_bogolyubov_r4_pos 1 A 100 (by omega) 4 1 (by omega) (by omega) hann_tr
    · rw [hcard]; omega
    · rw [hcard]; decide
  exact ⟨hsym, hcard, hspec_card, hann, h14, h41⟩

end Erdos142.M03_2D_Bogolyubov
