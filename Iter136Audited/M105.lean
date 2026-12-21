set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M105 — Mixed Linear-Quadratic Factor Spreadness & `1.20x` Atom Increment (`M03`)

- **Original atlas filename:** `M03_MixedFactor_QuadSpreadness_120xCore.lean`
- **Namespace:** `Erdos142.M03MixedFactorSpreadness120x`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to Lean 4 tactic-script and proof-level errors (including one-line `;`
tactic scoping inside `by ...`, the `intFinSum_swap` base case, `intFinSum_indicator`
rewrite ordering, `Int.le_total 1 S` case splitting in `int_cs_1d`/`int_cs_2d`, an
unused argument in `hb_cancel`, and a proof-only `(1 * 1) % G = 1` / `(1 * 1) % H = 1`
assertion that fails at `G = 1` or `H = 1` in Theorems 2 and 3). No mathematical defects
were found in any of the 23 original theorem statements. All 23 original theorems are
proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core, using a
clean all-`G > 0` modular-translation lemma `intFinSum_mod_add` to cover `G = 1` and
`H = 1` uniformly, together with supplementary constant-fiber evaluation and explicit
non-vacuity witnesses (`m03_mixed_factor_const_fiber_eval`,
`nonvacuity_m03_spreadness_mixing`, `nonvacuity_m03_120x_atom_increment`).

**Exact formal boundary:** This module machine-checks elementary finite-sum identities
and Cauchy–Schwarz / inclusion-exclusion inequalities on an abstract finite product
model `Z/HZ × Z/GZ` whose 4-AP functional `T4_mix H G f` combines linear 4-APs
`u, u + v, u + 2v, u + 3v (mod H)` with the third-difference quadratic fiber constraint
`t3 ≡ t0 - 3*t1 + 3*t2 (mod G)`. Specifically, it proves: (1) exact 14-of-16 cross-term
annihilation `G^4 * T4_mix H G f = G^3 * T4_lin H (rowSum G f) + T4_mix H G (fiberFluct G f)`
whenever `gcd(G, 3) = 1`; (2) the physical-space quadratic interference bound
`(T4_mix H G g)^2 <= (G * varSum^2)^2` for all `H, G > 0` and all `g`; (3) spreadness-to-mixing
`407 * S_tot^4 <= 625 * H^2 * G * T4_mix H G f` (`407/625 = 0.6512`) whenever
`0 <= f <= M_cap` and `5 * H * G * M_cap <= 6 * S_tot`; and (4) the contrapositive
`1.20x` atom increment (`6 * S_tot < 5 * H * G * f u0 t0`) under 4-AP deficiency.
It does not formalize Gowers–Wolf or Green–Tao polynomial-factor equidistribution,
inverse `U^3` theory, or any transfer from subsets of `F_p^n` or `{1, ..., N}` to this
product model, and does not resolve Erdős Problem #142.
-/

namespace Erdos142.M03MixedFactorSpreadness120x

/-! ### Part 1: Finite Sums over `Int`, Bijection Invariance & 1D/2D Cauchy–Schwarz -/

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

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    push_cast
    grind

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

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) :
    0 <= intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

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

/-- Universal 1D bijection re-indexing lemma on `{0 .. M - 1}`. -/
theorem intFinSum_bijection (M : Nat) (φ ψ : Nat → Nat) (F : Nat → Int)
    (hφ_lt : ∀ x, x < M → φ x < M) (hψ_lt : ∀ y, y < M → ψ y < M)
    (hL : ∀ x, x < M → ψ (φ x) = x) (hR : ∀ y, y < M → φ (ψ y) = y) :
    intFinSum (fun x => F (φ x)) M = intFinSum F M := by
  have hstep1 : intFinSum (fun x => F (φ x)) M =
      intFinSum (fun x => intFinSum (fun y => if y = φ x then F y else 0) M) M := by
    apply intFinSum_congr M
    intro x hx
    rw [intFinSum_indicator F (φ x) M (hφ_lt x hx)]
  rw [hstep1, intFinSum_swap]
  apply intFinSum_congr M
  intro y hy
  have hc : ∀ x, x < M → (if y = φ x then F y else 0) = if x = ψ y then F y else 0 := by
    intro x hx
    by_cases he : x = ψ y
    · subst he
      rw [hR y hy]
      simp
    · have hne : y ≠ φ x := fun h => he (by rw [h, hL x hx])
      simp only [hne, ite_false, he]
  rw [intFinSum_congr M hc, intFinSum_indicator (fun _ => F y) (ψ y) M (hψ_lt y hy)]

/-- Universal 2D bijection re-indexing lemma on `{0 .. A - 1} × {0 .. B - 1}`. -/
theorem intFinSum_bijection2 (A B : Nat) (φ1 φ2 ψ1 ψ2 : Nat → Nat → Nat) (F : Nat → Nat → Int)
    (hφ1 : ∀ x y, x < A → y < B → φ1 x y < A) (hφ2 : ∀ x y, x < A → y < B → φ2 x y < B)
    (hψ1 : ∀ u v, u < A → v < B → ψ1 u v < A) (hψ2 : ∀ u v, u < A → v < B → ψ2 u v < B)
    (hL1 : ∀ x y, x < A → y < B → ψ1 (φ1 x y) (φ2 x y) = x)
    (hL2 : ∀ x y, x < A → y < B → ψ2 (φ1 x y) (φ2 x y) = y)
    (hR1 : ∀ u v, u < A → v < B → φ1 (ψ1 u v) (ψ2 u v) = u)
    (hR2 : ∀ u v, u < A → v < B → φ2 (ψ1 u v) (ψ2 u v) = v) :
    intFinSum (fun x => intFinSum (fun y => F (φ1 x y) (φ2 x y)) B) A =
    intFinSum (fun u => intFinSum (fun v => F u v) B) A := by
  have h1 : intFinSum (fun x => intFinSum (fun y => F (φ1 x y) (φ2 x y)) B) A =
      intFinSum (fun x => intFinSum (fun y =>
        intFinSum (fun u => intFinSum (fun v =>
          if u = φ1 x y ∧ v = φ2 x y then F u v else 0) B) A) B) A := by
    apply intFinSum_congr A
    intro x hx
    apply intFinSum_congr B
    intro y hy
    have hi : ∀ u, u < A →
        intFinSum (fun v => if u = φ1 x y ∧ v = φ2 x y then F u v else 0) B =
        if u = φ1 x y then F u (φ2 x y) else 0 := by
      intro u _
      by_cases hu : u = φ1 x y
      · subst hu
        simp only [true_and, ite_true]
        exact intFinSum_indicator (F (φ1 x y)) (φ2 x y) B (hφ2 x y hx hy)
      · simp only [hu, false_and, ite_false]
        exact intFinSum_zero B
    rw [intFinSum_congr A hi, intFinSum_indicator (fun u => F u (φ2 x y)) (φ1 x y) A (hφ1 x y hx hy)]
  rw [h1]
  have hsw1 : ∀ x,
      intFinSum (fun y => intFinSum (fun u => intFinSum (fun v =>
        if u = φ1 x y ∧ v = φ2 x y then F u v else 0) B) A) B =
      intFinSum (fun u => intFinSum (fun v => intFinSum (fun y =>
        if u = φ1 x y ∧ v = φ2 x y then F u v else 0) B) B) A := by
    intro x
    rw [intFinSum_swap]
    apply intFinSum_congr A
    intro u _
    rw [intFinSum_swap]
  rw [intFinSum_congr A (fun x _ => hsw1 x), intFinSum_swap]
  apply intFinSum_congr A
  intro u hu
  rw [intFinSum_swap]
  apply intFinSum_congr B
  intro v hv
  have hi2 : ∀ x, x < A →
      intFinSum (fun y => if u = φ1 x y ∧ v = φ2 x y then F u v else 0) B =
      if x = ψ1 u v then F u v else 0 := by
    intro x hx
    have hc : ∀ y, y < B →
        (if u = φ1 x y ∧ v = φ2 x y then F u v else 0) =
        if x = ψ1 u v then (if y = ψ2 u v then F u v else 0) else 0 := by
      intro y hy
      by_cases hxy : x = ψ1 u v ∧ y = ψ2 u v
      · rw [hxy.1, hxy.2, hR1 u v hu hv, hR2 u v hu hv]
        simp
      · have hne : ¬(u = φ1 x y ∧ v = φ2 x y) := by
          intro ⟨h1', h2'⟩
          apply hxy
          exact ⟨by rw [h1', h2', hL1 x y hx hy], by rw [h1', h2', hL2 x y hx hy]⟩
        by_cases hx1 : x = ψ1 u v
        · have hy1 : y ≠ ψ2 u v := fun h => hxy ⟨hx1, h⟩
          simp only [hne, ite_false]
          simp only [hx1, ite_true, hy1, ite_false]
        · simp only [hne, ite_false, hx1]
    rw [intFinSum_congr B hc]
    by_cases hx1 : x = ψ1 u v
    · simp only [hx1, ite_true]
      exact intFinSum_indicator (fun _ => F u v) (ψ2 u v) B (hψ2 u v hu hv)
    · simp only [hx1, ite_false]
      exact intFinSum_zero B
  rw [intFinSum_congr A hi2, intFinSum_indicator (fun _ => F u v) (ψ1 u v) A (hψ1 u v hu hv)]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => int_sq_nonneg (t * a i + s * b i))
    have he : intFinSum (fun i => (t * a i + s * b i) * (t * a i + s * b i)) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            (t * a i + s * b i) * (t * a i + s * b i) =
            (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i)),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_2d (a b : Nat → Nat → Int) (m k : Nat) :
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m) <=
    (intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m) *
    (intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m) := by
  let S := intFinSum (fun i => intFinSum (fun j => a i j * b i j) k) m
  let A := intFinSum (fun i => intFinSum (fun j => a i j * a i j) k) m
  let B := intFinSum (fun i => intFinSum (fun j => b i j * b i j) k) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => intFinSum_nonneg k (fun _ _ => int_sq_nonneg _))
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => intFinSum_nonneg k (fun j _ => int_sq_nonneg (t * a i j + s * b i j)))
    have he : intFinSum (fun i => intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      have hi : ∀ i, i < m → intFinSum (fun j => (t * a i j + s * b i j) * (t * a i j + s * b i j)) k =
          (t * t) * intFinSum (fun j => a i j * a i j) k +
          2 * (t * s) * intFinSum (fun j => a i j * b i j) k +
          (s * s) * intFinSum (fun j => b i j * b i j) k := by
        intro i _
        rw [intFinSum_congr k (fun j _ => by grind : ∀ j, j < k →
              (t * a i j + s * b i j) * (t * a i j + s * b i j) =
              (t * t) * (a i j * a i j) + 2 * (t * s) * (a i j * b i j) + (s * s) * (b i j * b i j)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
      rw [intFinSum_congr m hi, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) := Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

/-! ### Part 2: Mixed Linear-Quadratic 4-AP Model `T4_mix` & Exact 14-of-16 Orthogonal Annihilation -/

def t3Of (G t0 t1 t2 : Nat) : Nat := (t0 + (G - 3 % G) * t1 + 3 * t2) % G

def T4_mix (H G : Nat) (f : Nat → Nat → Int) : Int :=
  intFinSum (fun u => intFinSum (fun v =>
    intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
      f u t0 * f ((u + v) % H) t1 * f ((u + 2 * v) % H) t2 * f ((u + 3 * v) % H) (t3Of G t0 t1 t2)) G) G) G) H) H

def T4_lin (H : Nat) (a : Nat → Int) : Int :=
  intFinSum (fun u => intFinSum (fun v =>
    a u * a ((u + v) % H) * a ((u + 2 * v) % H) * a ((u + 3 * v) % H)) H) H

def rowSum (G : Nat) (f : Nat → Nat → Int) (u : Nat) : Int := intFinSum (fun t => f u t) G

def fiberFluct (G : Nat) (f : Nat → Nat → Int) (u t : Nat) : Int := (G : Int) * f u t - rowSum G f u

theorem fiberFluct_sum_zero (G : Nat) (f : Nat → Nat → Int) (u : Nat) :
    intFinSum (fun t => fiberFluct G f u t) G = 0 := by
  unfold fiberFluct rowSum
  rw [intFinSum_sub, intFinSum_mul_left, intFinSum_const]
  grind

/-- Modular translation bijection on `{0 .. G - 1}` for every `G > 0` (including `G = 1`). -/
theorem intFinSum_mod_add (G b : Nat) (hG : 0 < G) (F : Nat → Int) :
    intFinSum (fun t => F ((t + b) % G)) G = intFinSum F G := by
  let bNeg := (G - b % G) % G
  have hb_cancel : (b + bNeg) % G = 0 := by
    have hlt : b % G < G := Nat.mod_lt b hG
    show (b + (G - b % G) % G) % G = 0
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases h0 : b % G = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hsub_lt : G - b % G < G := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hsum : b % G + (G - b % G) = G := by omega
      rw [hsum, Nat.mod_self]
  let φ : Nat → Nat := fun t => (t + b) % G
  let ψ : Nat → Nat := fun y => (y + bNeg) % G
  have hL : ∀ t, t < G → ψ (φ t) = t := by
    intro t ht
    show ((t + b) % G + bNeg) % G = t
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod t, hb_cancel,
        Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht]
  have hR : ∀ y, y < G → φ (ψ y) = y := by
    intro y hy
    show ((y + bNeg) % G + b) % G = y
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm bNeg b,
        Nat.add_mod y, hb_cancel, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  exact intFinSum_bijection G φ ψ F (fun _ _ => Nat.mod_lt _ hG) (fun _ _ => Nat.mod_lt _ hG) hL hR

/-- Modular affine bijection on `{0 .. G - 1}` when `(a * inv) % G = 1`. -/
theorem intFinSum_mod_affine (G a inv b : Nat) (hG : 0 < G) (hinv : (a * inv) % G = 1) (F : Nat → Int) :
    intFinSum (fun t => F ((a * t + b) % G)) G = intFinSum F G := by
  let bNeg := (G - b % G) % G
  have hb_cancel : (b + bNeg) % G = 0 := by
    have hlt : b % G < G := Nat.mod_lt b hG
    show (b + (G - b % G) % G) % G = 0
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases h0 : b % G = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hsub_lt : G - b % G < G := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hsum : b % G + (G - b % G) = G := by omega
      rw [hsum, Nat.mod_self]
  let φ : Nat → Nat := fun t => (a * t + b) % G
  let ψ : Nat → Nat := fun y => (inv * (y + bNeg)) % G
  have hL : ∀ t, t < G → ψ (φ t) = t := by
    intro t ht
    show (inv * ((a * t + b) % G + bNeg)) % G = t
    have h1 : ((a * t + b) % G + bNeg) % G = (a * t) % G := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod (a * t), hb_cancel,
          Nat.add_zero, Nat.mod_mod]
    rw [Nat.mul_mod inv, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inv a,
        Nat.mul_mod (a * inv), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ht]
  have hR : ∀ y, y < G → φ (ψ y) = y := by
    intro y hy
    show (a * ((inv * (y + bNeg)) % G) + b) % G = y
    rw [Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (a * inv), hinv, Nat.one_mul, Nat.mod_mod,
        ← Nat.add_mod, Nat.add_assoc, Nat.add_mod y, Nat.add_comm bNeg b, hb_cancel,
        Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  exact intFinSum_bijection G φ ψ F (fun _ _ => Nat.mod_lt _ hG) (fun _ _ => Nat.mod_lt _ hG) hL hR

/-- **MAIN THEOREM 1 (EXACT 14-OF-16 CROSS-TERM ANNIHILATION ON ANY MIXED FACTOR `H × G` WITH `gcd(G, 3) = 1`)**:
    `G^4 * T4_mix H G f = G^3 * T4_lin H (rowSum G f) + T4_mix H G (fiberFluct G f)`. -/
theorem m03_mixed_factor_exact_16term_orthogonal_decomp (H G inv3 : Nat) (hG : 0 < G)
    (hinv3 : (3 * inv3) % G = 1) (f : Nat → Nat → Int) :
    ((G : Int) * (G : Int) * (G : Int) * (G : Int)) * T4_mix H G f =
    ((G : Int) * (G : Int) * (G : Int)) * T4_lin H (rowSum G f) + T4_mix H G (fiberFluct G f) := by
  let a := rowSum G f
  let g := fiberFluct G f
  have hsum_zero : ∀ (h : Nat → Int), (∀ i, i < G → h i = 0) → intFinSum h G = 0 := fun h hh => by
    calc intFinSum h G = intFinSum (fun _ => (0 : Int)) G := intFinSum_congr G hh
      _ = 0 := intFinSum_zero G
  have hinv_m3 : ((G - 3 % G) * ((G - inv3 % G) % G)) % G = 1 := by
    have hlt3 : 3 % G < G := Nat.mod_lt 3 hG
    have hlti : inv3 % G < G := Nat.mod_lt inv3 hG
    have h3i : ((3 % G) * (inv3 % G)) % G = 1 := by
      rw [← Nat.mul_mod]
      exact hinv3
    rw [Nat.mul_mod (G - 3 % G), Nat.mod_mod, ← Nat.mul_mod]
    have hre : (G - 3 % G) * (G - inv3 % G) + G * (3 % G + inv3 % G) = G * G + (3 % G) * (inv3 % G) := by
      have hI : (((G - 3 % G) * (G - inv3 % G) + G * (3 % G + inv3 % G) : Nat) : Int) =
                ((G * G + (3 % G) * (inv3 % G) : Nat) : Int) := by
        push_cast
        rw [Int.ofNat_sub (by omega : 3 % G <= G), Int.ofNat_sub (by omega : inv3 % G <= G)]
        grind
      omega
    have hm : ((G - 3 % G) * (G - inv3 % G) + G * (3 % G + inv3 % G)) % G =
              (G * G + (3 % G) * (inv3 % G)) % G := by
      rw [hre]
    rw [Nat.add_mul_mod_self_left, Nat.add_mod (G * G), Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hm
    rw [hm]
    exact h3i
  have hkill_t0 : ∀ (w1 w2 w3 : Nat → Int) (c : Int), intFinSum w3 G = 0 →
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        c * w1 t1 * w2 t2 * w3 (t3Of G t0 t1 t2)) G) G) G = 0 := by
    intro w1 w2 w3 c hw3
    rw [intFinSum_swap]
    apply hsum_zero
    intro t1 _
    rw [intFinSum_swap]
    apply hsum_zero
    intro t2 _
    have hre : ∀ t0, t0 < G →
        c * w1 t1 * w2 t2 * w3 (t3Of G t0 t1 t2) =
        (c * w1 t1 * w2 t2) * w3 ((t0 + ((G - 3 % G) * t1 + 3 * t2)) % G) := fun t0 _ => by
      unfold t3Of
      rw [Nat.add_assoc]
    rw [intFinSum_congr G hre, intFinSum_mul_left,
        intFinSum_mod_add G ((G - 3 % G) * t1 + 3 * t2) hG w3, hw3, Int.mul_zero]
  have hkill_t1 : ∀ (w0 w2 w3 : Nat → Int) (c : Int), intFinSum w3 G = 0 →
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        w0 t0 * c * w2 t2 * w3 (t3Of G t0 t1 t2)) G) G) G = 0 := by
    intro w0 w2 w3 c hw3
    apply hsum_zero
    intro t0 _
    rw [intFinSum_swap]
    apply hsum_zero
    intro t2 _
    have hre : ∀ t1, t1 < G →
        w0 t0 * c * w2 t2 * w3 (t3Of G t0 t1 t2) =
        (w0 t0 * c * w2 t2) * w3 (((G - 3 % G) * t1 + (t0 + 3 * t2)) % G) := fun t1 _ => by
      unfold t3Of
      congr 2
      congr 1
      omega
    rw [intFinSum_congr G hre, intFinSum_mul_left,
        intFinSum_mod_affine G (G - 3 % G) ((G - inv3 % G) % G) (t0 + 3 * t2) hG hinv_m3 w3,
        hw3, Int.mul_zero]
  have hkill_t2 : ∀ (w0 w1 w3 : Nat → Int) (c : Int), intFinSum w3 G = 0 →
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        w0 t0 * w1 t1 * c * w3 (t3Of G t0 t1 t2)) G) G) G = 0 := by
    intro w0 w1 w3 c hw3
    apply hsum_zero
    intro t0 _
    apply hsum_zero
    intro t1 _
    have hre : ∀ t2, t2 < G →
        w0 t0 * w1 t1 * c * w3 (t3Of G t0 t1 t2) =
        (w0 t0 * w1 t1 * c) * w3 ((3 * t2 + (t0 + (G - 3 % G) * t1)) % G) := fun t2 _ => by
      unfold t3Of
      congr 2
      congr 1
      omega
    rw [intFinSum_congr G hre, intFinSum_mul_left,
        intFinSum_mod_affine G 3 inv3 (t0 + (G - 3 % G) * t1) hG hinv3 w3,
        hw3, Int.mul_zero]
  have hkill_free3 : ∀ (w0 w1 w2 : Nat → Int) (c : Int),
      (intFinSum w0 G = 0 ∨ intFinSum w1 G = 0 ∨ intFinSum w2 G = 0) →
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        w0 t0 * w1 t1 * w2 t2 * c) G) G) G = 0 := by
    intro w0 w1 w2 c h0
    have hfac : intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
          w0 t0 * w1 t1 * w2 t2 * c) G) G) G =
        intFinSum w0 G * intFinSum w1 G * intFinSum w2 G * c := by
      have s1 : ∀ t0 t1, intFinSum (fun t2 => w0 t0 * w1 t1 * w2 t2 * c) G =
          (w0 t0 * w1 t1 * c) * intFinSum w2 G := fun t0 t1 => by
        rw [intFinSum_congr G (fun t2 _ => by grind : ∀ t2, t2 < G →
              w0 t0 * w1 t1 * w2 t2 * c = (w0 t0 * w1 t1 * c) * w2 t2),
            intFinSum_mul_left]
      rw [intFinSum_congr G (fun t0 _ => by
            rw [intFinSum_congr G (fun t1 _ => s1 t0 t1),
                intFinSum_congr G (fun t1 _ => by grind : ∀ t1, t1 < G →
                  (w0 t0 * w1 t1 * c) * intFinSum w2 G = (w0 t0 * c * intFinSum w2 G) * w1 t1),
                intFinSum_mul_left])]
      rw [intFinSum_congr G (fun t0 _ => by grind : ∀ t0, t0 < G →
            (w0 t0 * c * intFinSum w2 G) * intFinSum w1 G =
            (intFinSum w1 G * intFinSum w2 G * c) * w0 t0),
          intFinSum_mul_left]
      grind
    rw [hfac]
    cases h0 with
    | inl h => rw [h]; simp
    | inr h =>
      cases h with
      | inl h => rw [h]; simp
      | inr h => rw [h]; simp
  have hinner : ∀ u0 u1 u2 u3,
      ((G : Int) * (G : Int) * (G : Int) * (G : Int)) *
        intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
          f u0 t0 * f u1 t1 * f u2 t2 * f u3 (t3Of G t0 t1 t2)) G) G) G =
      ((G : Int) * (G : Int) * (G : Int)) * (a u0 * a u1 * a u2 * a u3) +
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        g u0 t0 * g u1 t1 * g u2 t2 * g u3 (t3Of G t0 t1 t2)) G) G) G := by
    intro u0 u1 u2 u3
    have hG_f : ∀ u t, (G : Int) * f u t = a u + g u t := fun u t => by
      show (G : Int) * f u t = rowSum G f u + ((G : Int) * f u t - rowSum G f u)
      omega
    have hL : ((G : Int) * (G : Int) * (G : Int) * (G : Int)) *
        intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
          f u0 t0 * f u1 t1 * f u2 t2 * f u3 (t3Of G t0 t1 t2)) G) G) G =
      intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 =>
        (a u0 + g u0 t0) * (a u1 + g u1 t1) * (a u2 + g u2 t2) *
        (a u3 + g u3 (t3Of G t0 t1 t2))) G) G) G := by
      rw [← intFinSum_mul_left]
      apply intFinSum_congr G
      intro t0 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr G
      intro t1 _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr G
      intro t2 _
      rw [← hG_f u0 t0, ← hG_f u1 t1, ← hG_f u2 t2, ← hG_f u3 (t3Of G t0 t1 t2)]
      grind
    rw [hL]
    have hsplit : ∀ t0 t1 t2,
        (a u0 + g u0 t0) * (a u1 + g u1 t1) * (a u2 + g u2 t2) * (a u3 + g u3 (t3Of G t0 t1 t2)) =
        ((a u0 * a u1 * a u2 * a u3) +
         (a u0 * a u1 * g u2 t2 * a u3) + (a u0 * g u1 t1 * (a u2 + g u2 t2) * a u3) +
         (g u0 t0 * (a u1 + g u1 t1) * (a u2 + g u2 t2) * a u3)) +
        ((a u0 * (a u1 + g u1 t1) * (a u2 + g u2 t2) * g u3 (t3Of G t0 t1 t2)) +
         (g u0 t0 * a u1 * (a u2 + g u2 t2) * g u3 (t3Of G t0 t1 t2)) +
         (g u0 t0 * g u1 t1 * a u2 * g u3 (t3Of G t0 t1 t2)) +
         (g u0 t0 * g u1 t1 * g u2 t2 * g u3 (t3Of G t0 t1 t2))) := fun _ _ _ => by grind
    have h3sum_add : ∀ (F1 F2 : Nat → Nat → Nat → Int),
        intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 => F1 t0 t1 t2 + F2 t0 t1 t2) G) G) G =
        intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 => F1 t0 t1 t2) G) G) G +
        intFinSum (fun t0 => intFinSum (fun t1 => intFinSum (fun t2 => F2 t0 t1 t2) G) G) G := fun F1 F2 => by
      rw [intFinSum_congr G (fun t0 _ => by
            rw [intFinSum_congr G (fun t1 _ => intFinSum_add _ _ G), intFinSum_add]),
          intFinSum_add]
    rw [intFinSum_congr G (fun t0 _ =>
          intFinSum_congr G (fun t1 _ => intFinSum_congr G (fun t2 _ => hsplit t0 t1 t2)))]
    rw [h3sum_add, h3sum_add, h3sum_add, h3sum_add, h3sum_add, h3sum_add, h3sum_add]
    have hconst : intFinSum (fun _ => intFinSum (fun _ => intFinSum (fun _ =>
          a u0 * a u1 * a u2 * a u3) G) G) G =
        ((G : Int) * (G : Int) * (G : Int)) * (a u0 * a u1 * a u2 * a u3) := by
      rw [intFinSum_congr G (fun _ _ => by
            rw [intFinSum_congr G (fun _ _ => intFinSum_const _ G), intFinSum_const]),
          intFinSum_const]
      grind
    have z1 := hkill_free3 (fun _ => a u0) (fun _ => a u1) (g u2) (a u3)
      (Or.inr (Or.inr (fiberFluct_sum_zero G f u2)))
    have z2 := hkill_free3 (fun _ => a u0) (g u1) (fun t => a u2 + g u2 t) (a u3)
      (Or.inr (Or.inl (fiberFluct_sum_zero G f u1)))
    have z3 := hkill_free3 (g u0) (fun t => a u1 + g u1 t) (fun t => a u2 + g u2 t) (a u3)
      (Or.inl (fiberFluct_sum_zero G f u0))
    have z4 := hkill_t0 (fun t => a u1 + g u1 t) (fun t => a u2 + g u2 t) (g u3) (a u0)
      (fiberFluct_sum_zero G f u3)
    have z5 := hkill_t1 (g u0) (fun t => a u2 + g u2 t) (g u3) (a u1)
      (fiberFluct_sum_zero G f u3)
    have z6 := hkill_t2 (g u0) (g u1) (g u3) (a u2)
      (fiberFluct_sum_zero G f u3)
    rw [hconst, z1, z2, z3, z4, z5, z6]
    omega
  unfold T4_mix T4_lin
  rw [← intFinSum_mul_left, ← intFinSum_mul_left]
  rw [intFinSum_congr H (fun u _ => by
        rw [← intFinSum_mul_left,
            intFinSum_congr H (fun v _ =>
              hinner u ((u + v) % H) ((u + 2 * v) % H) ((u + 3 * v) % H)),
            intFinSum_add]),
      intFinSum_add]
  congr 1
  apply intFinSum_congr H
  intro u _
  rw [intFinSum_mul_left]

/-! ### Part 3: Exact Physical-Space Cauchy–Schwarz Interference Bound (`|T4_mix(g)| <= G * (∑ g^2)^2`) -/

def Bpair (G : Nat) (g : Nat → Nat → Int) (u0 u1 s : Nat) : Int :=
  intFinSum (fun t1 => g u0 ((s + 3 * t1) % G) * g u1 t1) G

/-- **MAIN THEOREM 2 (EXACT PHYSICAL-SPACE QUADRATIC INTERFERENCE BOUND — ZERO FOURIER)**:
    For ANY `H, G >= 1` and ANY `g : Nat → Nat → Int`:
      `(T4_mix H G g)^2 <= (G * (∑_{u < H, t < G} g(u, t)^2)^2)^2`. -/
theorem m03_mixed_factor_quadratic_interference_bound (H G : Nat) (hH : 0 < H) (hG : 0 < G)
    (g : Nat → Nat → Int) :
    let varSum := intFinSum (fun u => intFinSum (fun t => g u t * g u t) G) H
    T4_mix H G g * T4_mix H G g <= ((G : Int) * (varSum * varSum)) * ((G : Int) * (varSum * varSum)) := by
  intro varSum
  have hB_repr : T4_mix H G g =
      intFinSum (fun u => intFinSum (fun v =>
        intFinSum (fun s =>
          Bpair G g u ((u + v) % H) s *
          Bpair G g ((u + 3 * v) % H) ((u + 2 * v) % H) s) G) H) H := by
    unfold T4_mix
    apply intFinSum_congr H
    intro u _
    apply intFinSum_congr H
    intro v _
    let u1 := (u + v) % H
    let u2 := (u + 2 * v) % H
    let u3 := (u + 3 * v) % H
    have ht3_simp : ∀ s t1 t2, t3Of G ((s + 3 * t1) % G) t1 t2 = (s + 3 * t2) % G := by
      intro s t1 t2
      unfold t3Of
      let c := 3 % G
      have hc : c < G := Nat.mod_lt 3 hG
      have hmul_c : ((G - c) * t1 + c * t1) % G = 0 := by
        have he : (G - c) * t1 + c * t1 = G * t1 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [he, Nat.mul_mod_right]
      have h3_c : (3 * t1) % G = (c * t1) % G := by
        show (3 * t1) % G = ((3 % G) * t1) % G
        rw [Nat.mul_mod 3 t1, Nat.mul_mod (3 % G) t1, Nat.mod_mod]
      rw [Nat.add_mod, Nat.add_mod ((s + 3 * t1) % G), Nat.mod_mod,
          ← Nat.add_mod (s + 3 * t1), ← Nat.add_mod]
      have h1 : (s + 3 * t1 + (G - c) * t1 + 3 * t2) % G =
                (s + c * t1 + (G - c) * t1 + 3 * t2) % G := by
        rw [Nat.add_mod (s + 3 * t1 + (G - c) * t1),
            Nat.add_mod (s + 3 * t1),
            Nat.add_mod s (3 * t1), h3_c,
            ← Nat.add_mod s (c * t1),
            ← Nat.add_mod (s + c * t1),
            ← Nat.add_mod (s + c * t1 + (G - c) * t1)]
      rw [h1]
      have hre : s + c * t1 + (G - c) * t1 + 3 * t2 = (s + 3 * t2) + ((G - c) * t1 + c * t1) := by omega
      rw [hre, Nat.add_mod, hmul_c, Nat.add_zero, Nat.mod_mod]
    rw [intFinSum_swap]
    have h1 : ∀ t1, t1 < G →
        intFinSum (fun t0 => intFinSum (fun t2 =>
          g u t0 * g u1 t1 * g u2 t2 * g u3 (t3Of G t0 t1 t2)) G) G =
        intFinSum (fun s => intFinSum (fun t2 =>
          g u ((s + 3 * t1) % G) * g u1 t1 * g u2 t2 * g u3 ((s + 3 * t2) % G)) G) G := by
      intro t1 _
      have hbij := intFinSum_mod_add G (3 * t1) hG
        (fun t0 => intFinSum (fun t2 => g u t0 * g u1 t1 * g u2 t2 * g u3 (t3Of G t0 t1 t2)) G)
      rw [← hbij]
      apply intFinSum_congr G
      intro s _
      apply intFinSum_congr G
      intro t2 _
      rw [ht3_simp s t1 t2]
    rw [intFinSum_congr G h1, intFinSum_swap]
    apply intFinSum_congr G
    intro s _
    unfold Bpair
    rw [← intFinSum_mul_right]
    apply intFinSum_congr G
    intro t1 _
    rw [← intFinSum_mul_left]
    apply intFinSum_congr G
    intro t2 _
    grind
  have hcs_uv : T4_mix H G g * T4_mix H G g <=
      (intFinSum (fun u => intFinSum (fun v => intFinSum (fun s =>
        Bpair G g u ((u + v) % H) s * Bpair G g u ((u + v) % H) s) G) H) H) *
      (intFinSum (fun u => intFinSum (fun v => intFinSum (fun s =>
        Bpair G g ((u + 3 * v) % H) ((u + 2 * v) % H) s *
        Bpair G g ((u + 3 * v) % H) ((u + 2 * v) % H) s) G) H) H) := by
    rw [hB_repr]
    have hflat : ∀ (F : Nat → Nat → Int),
        intFinSum (fun u => intFinSum (fun v => F u v) H) H =
        intFinSum (fun w => F (w / H) (w % H)) (H * H) := by
      intro F
      have hsp : ∀ k, intFinSum (fun w => F (w / H) (w % H)) (k * H) =
          intFinSum (fun u => intFinSum (fun v => F u v) H) k := by
        intro k
        induction k with
        | zero => simp [intFinSum]
        | succ q ih =>
          have hs : ∀ t, intFinSum (fun w => F (w / H) (w % H)) (q * H + t) =
              intFinSum (fun w => F (w / H) (w % H)) (q * H) +
              intFinSum (fun v => F ((q * H + v) / H) ((q * H + v) % H)) t := by
            intro t
            induction t with
            | zero => simp [intFinSum]
            | succ r ihr =>
              have he : q * H + (r + 1) = (q * H + r) + 1 := by omega
              rw [he]
              simp only [intFinSum]
              rw [ihr]
              omega
          rw [Nat.succ_mul, hs H, ih]
          simp only [intFinSum]
          congr 1
          apply intFinSum_congr H
          intro v hv
          rw [Nat.mul_comm q H, Nat.add_comm (H * q) v, Nat.add_mul_div_left _ _ hH,
              Nat.div_eq_of_lt hv, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      exact (hsp H).symm
    rw [hflat, hflat, hflat]
    exact int_cs_2d
      (fun w s => Bpair G g (w / H) ((w / H + w % H) % H) s)
      (fun w s => Bpair G g ((w / H + 3 * (w % H)) % H) ((w / H + 2 * (w % H)) % H) s)
      (H * H) G
  let E_B := intFinSum (fun u0 => intFinSum (fun u1 =>
    intFinSum (fun s => Bpair G g u0 u1 s * Bpair G g u0 u1 s) G) H) H
  have hbij1 : intFinSum (fun u => intFinSum (fun v => intFinSum (fun s =>
      Bpair G g u ((u + v) % H) s * Bpair G g u ((u + v) % H) s) G) H) H = E_B := by
    exact intFinSum_bijection2 H H
      (fun u _ => u) (fun u v => (u + v) % H)
      (fun u0 _ => u0) (fun u0 u1 => (u1 + (H - u0 % H)) % H)
      (fun u0 u1 => intFinSum (fun s => Bpair G g u0 u1 s * Bpair G g u0 u1 s) G)
      (fun _ _ hu _ => hu) (fun _ _ _ _ => Nat.mod_lt _ hH)
      (fun _ _ hu0 _ => hu0) (fun _ _ _ _ => Nat.mod_lt _ hH)
      (fun _ _ _ _ => rfl)
      (fun u v hu hv => by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hu]
        have hre : u + v + (H - u) = v + H := by omega
        rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hv])
      (fun _ _ _ _ => rfl)
      (fun u0 u1 hu0 hu1 => by
        rw [Nat.add_mod u0, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hu0]
        have hre : u0 + (u1 + (H - u0)) = u1 + H := by omega
        rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hu1])
  have hcancel_H : ∀ x y k, (x + k) % H = (y + k) % H → x < H → y < H → x = y := by
    intro x y k heq hx hy
    have hk : (k + (H - k % H)) % H = 0 := by
      have hl : k % H < H := Nat.mod_lt k hH
      by_cases h0 : k % H = 0
      · rw [h0, Nat.sub_zero, Nat.add_mod_right, h0]
      · have hsub_lt : H - k % H < H := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hsub_lt]
        have hsum : k % H + (H - k % H) = H := by omega
        rw [hsum, Nat.mod_self]
    have h2 : (x + k + (H - k % H)) % H = (y + k + (H - k % H)) % H := by
      rw [Nat.add_mod (x + k), heq, ← Nat.add_mod]
    rw [Nat.add_assoc, Nat.add_mod x, hk, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx,
        Nat.add_assoc, Nat.add_mod y, hk, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy] at h2
    exact h2
  have hbij2 : intFinSum (fun u => intFinSum (fun v => intFinSum (fun s =>
      Bpair G g ((u + 3 * v) % H) ((u + 2 * v) % H) s *
      Bpair G g ((u + 3 * v) % H) ((u + 2 * v) % H) s) G) H) H = E_B := by
    let φ1 : Nat → Nat → Nat := fun u v => (u + 3 * v) % H
    let φ2 : Nat → Nat → Nat := fun u v => (u + 2 * v) % H
    let ψ1 : Nat → Nat → Nat := fun u0 u1 => (3 * u1 + 2 * (H - u0)) % H
    let ψ2 : Nat → Nat → Nat := fun u0 u1 => (u0 + (H - u1)) % H
    exact intFinSum_bijection2 H H φ1 φ2 ψ1 ψ2
      (fun u0 u1 => intFinSum (fun s => Bpair G g u0 u1 s * Bpair G g u0 u1 s) G)
      (fun _ _ _ _ => Nat.mod_lt _ hH) (fun _ _ _ _ => Nat.mod_lt _ hH)
      (fun _ _ _ _ => Nat.mod_lt _ hH) (fun _ _ _ _ => Nat.mod_lt _ hH)
      (fun u v hu _ => by
        show (3 * ((u + 2 * v) % H) + 2 * (H - (u + 3 * v) % H)) % H = u
        have hlt1 : (u + 3 * v) % H < H := Nat.mod_lt (u + 3 * v) hH
        have h1 : (3 * ((u + 2 * v) % H) + 2 * (H - (u + 3 * v) % H) + 2 * ((u + 3 * v) % H)) % H =
                  (u + 2 * ((u + 3 * v) % H)) % H := by
          have hL : (3 * ((u + 2 * v) % H) + 2 * (H - (u + 3 * v) % H) + 2 * ((u + 3 * v) % H)) % H =
                    (3 * (u + 2 * v)) % H := by
            have he : 3 * ((u + 2 * v) % H) + 2 * (H - (u + 3 * v) % H) + 2 * ((u + 3 * v) % H) =
                      3 * ((u + 2 * v) % H) + 2 * H := by omega
            rw [he, Nat.add_mul_mod_self_right, Nat.mul_mod 3, Nat.mod_mod, ← Nat.mul_mod]
          have hR : (u + 2 * ((u + 3 * v) % H)) % H = (3 * (u + 2 * v)) % H := by
            rw [Nat.add_mod u, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            congr 1
            omega
          rw [hL, hR]
        apply hcancel_H _ u (2 * ((u + 3 * v) % H)) _ (Nat.mod_lt _ hH) hu
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact h1)
      (fun u v _ hv => by
        show ((u + 3 * v) % H + (H - (u + 2 * v) % H)) % H = v
        have hlt2 : (u + 2 * v) % H < H := Nat.mod_lt (u + 2 * v) hH
        have h1 : ((u + 3 * v) % H + (H - (u + 2 * v) % H) + (u + 2 * v) % H) % H =
                  (v + (u + 2 * v) % H) % H := by
          have he : (u + 3 * v) % H + (H - (u + 2 * v) % H) + (u + 2 * v) % H =
                    (u + 3 * v) % H + H := by omega
          rw [he, Nat.add_mod_right, Nat.mod_mod, Nat.add_mod v, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        apply hcancel_H _ v ((u + 2 * v) % H) _ (Nat.mod_lt _ hH) hv
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact h1)
      (fun u0 u1 hu0 hu1 => by
        show ((3 * u1 + 2 * (H - u0)) % H + 3 * ((u0 + (H - u1)) % H)) % H = u0
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod 3, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hre : 3 * u1 + 2 * (H - u0) + 3 * (u0 + (H - u1)) = u0 + 5 * H := by omega
        rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0])
      (fun u0 u1 hu0 hu1 => by
        show ((3 * u1 + 2 * (H - u0)) % H + 2 * ((u0 + (H - u1)) % H)) % H = u1
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hre : 3 * u1 + 2 * (H - u0) + 2 * (u0 + (H - u1)) = u1 + 4 * H := by omega
        rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu1])
  rw [hbij1, hbij2] at hcs_uv
  have hEB_le : E_B <= (G : Int) * (varSum * varSum) := by
    have hpt : ∀ u0 u1 s, Bpair G g u0 u1 s * Bpair G g u0 u1 s <=
        (G : Int) * intFinSum (fun t1 =>
          (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1)) G := by
      intro u0 u1 s
      unfold Bpair
      have hcs := int_cs_1d (fun _ => (1 : Int)) (fun t1 => g u0 ((s + 3 * t1) % G) * g u1 t1) G
      rw [intFinSum_congr G (fun t1 _ => by simp : ∀ t1, t1 < G →
            (1 : Int) * (g u0 ((s + 3 * t1) % G) * g u1 t1) = g u0 ((s + 3 * t1) % G) * g u1 t1),
          intFinSum_congr G (fun _ _ => by simp : ∀ t1, t1 < G → (1 : Int) * 1 = 1),
          intFinSum_const, Int.mul_one] at hcs
      rw [intFinSum_congr G (fun t1 _ => by grind : ∀ t1, t1 < G →
            (g u0 ((s + 3 * t1) % G) * g u1 t1) * (g u0 ((s + 3 * t1) % G) * g u1 t1) =
            (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1))] at hcs
      exact hcs
    have hsum_EB : E_B <= intFinSum (fun u0 => intFinSum (fun u1 =>
        (G : Int) * intFinSum (fun s => intFinSum (fun t1 =>
          (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1)) G) G) H) H := by
      apply intFinSum_mono H
      intro u0 _
      apply intFinSum_mono H
      intro u1 _
      rw [← intFinSum_mul_left]
      exact intFinSum_mono G (fun s _ => hpt u0 u1 s)
    have heval : intFinSum (fun u0 => intFinSum (fun u1 =>
        (G : Int) * intFinSum (fun s => intFinSum (fun t1 =>
          (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1)) G) G) H) H =
        (G : Int) * (varSum * varSum) := by
      have hs_eval : ∀ u0 u1,
          intFinSum (fun s => intFinSum (fun t1 =>
            (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1)) G) G =
          intFinSum (fun y => g u0 y * g u0 y) G * intFinSum (fun t1 => g u1 t1 * g u1 t1) G := by
        intro u0 u1
        rw [intFinSum_swap]
        have ht1 : ∀ t1, t1 < G →
            intFinSum (fun s =>
              (g u0 ((s + 3 * t1) % G) * g u0 ((s + 3 * t1) % G)) * (g u1 t1 * g u1 t1)) G =
            intFinSum (fun y => g u0 y * g u0 y) G * (g u1 t1 * g u1 t1) := by
          intro t1 _
          rw [intFinSum_mul_right]
          congr 1
          exact intFinSum_mod_add G (3 * t1) hG (fun y => g u0 y * g u0 y)
        rw [intFinSum_congr G ht1, intFinSum_mul_left]
      rw [intFinSum_congr H (fun u0 _ => by
            rw [intFinSum_congr H (fun u1 _ => by rw [hs_eval u0 u1]),
                intFinSum_mul_left, intFinSum_mul_left]),
          intFinSum_mul_left, intFinSum_mul_right]
    rw [heval] at hsum_EB
    exact hsum_EB
  have hEB_nn : 0 <= E_B :=
    intFinSum_nonneg H (fun _ _ => intFinSum_nonneg H (fun _ _ => intFinSum_nonneg G (fun _ _ => int_sq_nonneg _)))
  exact Int.le_trans hcs_uv (Int.mul_le_mul hEB_le hEB_le hEB_nn (Int.le_trans hEB_nn hEB_le))

/-! ### Part 4: Theorems 3 & 4 — Quadratic Spreadness ⇒ 4-AP Mixing (`407/625`) & `1.20x` Atom Increment -/

/-- Elementary 4-variable inclusion-exclusion on `[0, B]`:
    `B^3 * (x0 + x1 + x2 + x3 - 3 * B) <= x0 * x1 * x2 * x3`. -/
theorem quad_incl_excl_box (B x0 x1 x2 x3 : Int)
    (h0 : 0 <= x0 ∧ x0 <= B) (h1 : 0 <= x1 ∧ x1 <= B)
    (h2 : 0 <= x2 ∧ x2 <= B) (h3 : 0 <= x3 ∧ x3 <= B) :
    B * B * B * (x0 + x1 + x2 + x3 - 3 * B) <= x0 * x1 * x2 * x3 := by
  have hB : 0 <= B := by omega
  have t1 : x0 * (B - x1) * (B * B) <= B * (B - x1) * (B * B) :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h0.2 (by omega)) (Int.mul_nonneg hB hB)
  have t2 : (x0 * x1) * (B - x2) * B <= (B * B) * (B - x2) * B :=
    Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul h0.2 h1.2 h1.1 hB) (by omega)) hB
  have t3 : (x0 * x1 * x2) * (B - x3) <= (B * B * B) * (B - x3) :=
    Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul (Int.mul_le_mul h0.2 h1.2 h1.1 hB) h2.2 h2.1 (Int.mul_nonneg hB hB)) (by omega)
  grind

/-- **MAIN THEOREM 3 (QUADRATIC SPREADNESS ⇒ 4-AP MIXING ON ANY MIXED FACTOR `H × G` WITH `gcd(G, 3) = 1`)**:
    If `0 <= f u t <= M_cap` everywhere on `H × G` and `5 * H * G * M_cap <= 6 * S_tot`
    (no atom exceeds `1.20 * α`), then `407 * S_tot^4 <= 625 * H^2 * G * T4_mix H G f`
    (`T4_mix >= 0.6512 * α^4`). -/
theorem m03_mixed_factor_spreadness_implies_4ap_mixing (H G inv3 : Nat) (hH : 0 < H) (hG : 0 < G)
    (hinv3 : (3 * inv3) % G = 1) (f : Nat → Nat → Int) (M_cap : Int)
    (hbounds : ∀ u t, u < H → t < G → 0 <= f u t ∧ f u t <= M_cap)
    (hspread : 5 * (H : Int) * (G : Int) * M_cap <= 6 * intFinSum (fun u => intFinSum (fun t => f u t) G) H) :
    let S_tot := intFinSum (fun u => intFinSum (fun t => f u t) G) H
    407 * (S_tot * S_tot * S_tot * S_tot) <= 625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f := by
  intro S_tot
  let a := rowSum G f
  let g := fiberFluct G f
  let varSum := intFinSum (fun u => intFinSum (fun t => g u t * g u t) G) H
  have hS_nn : 0 <= S_tot :=
    intFinSum_nonneg H (fun u hu => intFinSum_nonneg G (fun t ht => (hbounds u t hu ht).1))
  have hM_nn : 0 <= M_cap := by
    have hb0 := hbounds 0 0 hH hG
    omega
  have hS_le_HGM : S_tot <= (H : Int) * (G : Int) * M_cap := by
    have h1 := intFinSum_mono H (fun u hu => intFinSum_mono G (fun t ht => (hbounds u t hu ht).2))
    rw [intFinSum_congr H (fun _ _ => intFinSum_const M_cap G), intFinSum_const] at h1
    grind
  have ha_bounds : ∀ u, u < H → 0 <= a u ∧ a u <= (G : Int) * M_cap := fun u hu => by
    show 0 <= rowSum G f u ∧ rowSum G f u <= (G : Int) * M_cap
    unfold rowSum
    refine ⟨intFinSum_nonneg G (fun t ht => (hbounds u t hu ht).1), ?_⟩
    have hle := intFinSum_mono G (fun t ht => (hbounds u t hu ht).2)
    rw [intFinSum_const] at hle
    exact hle
  have hvar_le : 5 * (H : Int) * varSum <= (G : Int) * (S_tot * S_tot) := by
    have hvar_id : varSum =
        (G : Int) * ((G : Int) * intFinSum (fun u => intFinSum (fun t => f u t * f u t) G) H -
                     intFinSum (fun u => a u * a u) H) := by
      have hu_eq : ∀ u, u < H →
          intFinSum (fun t => ((G : Int) * f u t - a u) * ((G : Int) * f u t - a u)) G =
          (G : Int) * ((G : Int) * intFinSum (fun t => f u t * f u t) G - a u * a u) := by
        intro u _
        rw [intFinSum_congr G (fun t _ => by grind : ∀ t, t < G →
              ((G : Int) * f u t - a u) * ((G : Int) * f u t - a u) =
              ((G : Int) * (G : Int)) * (f u t * f u t) + (-(2 * (G : Int) * a u)) * f u t + (a u * a u)),
            intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_const]
        change ((G : Int) * (G : Int)) * intFinSum (fun t => f u t * f u t) G +
               (-(2 * (G : Int) * a u)) * a u + (G : Int) * (a u * a u) = _
        grind
      change intFinSum (fun u => intFinSum (fun t =>
        ((G : Int) * f u t - a u) * ((G : Int) * f u t - a u)) G) H = _
      rw [intFinSum_congr H hu_eq, intFinSum_mul_left, intFinSum_sub, intFinSum_mul_left]
    have hcs_a : S_tot * S_tot <= (H : Int) * intFinSum (fun u => a u * a u) H := by
      have hc := int_cs_1d (fun _ => (1 : Int)) a H
      rw [intFinSum_congr H (fun _ _ => by simp : ∀ u, u < H → (1 : Int) * a u = a u),
          intFinSum_congr H (fun _ _ => by simp : ∀ u, u < H → (1 : Int) * 1 = 1),
          intFinSum_const, Int.mul_one] at hc
      exact hc
    have hsq_le : intFinSum (fun u => intFinSum (fun t => f u t * f u t) G) H <= M_cap * S_tot := by
      have h1 := intFinSum_mono H (fun u hu => intFinSum_mono G (fun t ht =>
        Int.mul_le_mul_of_nonneg_right (hbounds u t hu ht).2 (hbounds u t hu ht).1))
      rw [intFinSum_congr H (fun u _ => intFinSum_mul_left M_cap (f u) G), intFinSum_mul_left] at h1
      exact h1
    have hHvar : (H : Int) * varSum <= (G : Int) * S_tot * ((H : Int) * (G : Int) * M_cap - S_tot) := by
      rw [hvar_id]
      have h1 := Int.mul_le_mul_of_nonneg_left hsq_le
        (Int.mul_nonneg (by omega : (0 : Int) <= H)
          (Int.mul_nonneg (by omega : (0 : Int) <= G) (by omega : (0 : Int) <= G)))
      have h2 := Int.mul_le_mul_of_nonneg_left hcs_a (by omega : (0 : Int) <= G)
      grind
    have hmul5 := Int.mul_le_mul_of_nonneg_left hHvar (by omega : (0 : Int) <= 5)
    have h5gap : 5 * ((H : Int) * (G : Int) * M_cap - S_tot) <= S_tot := by grind
    have h2 := Int.mul_le_mul_of_nonneg_left h5gap (Int.mul_nonneg (by omega : (0 : Int) <= G) hS_nn)
    grind
  have hT4g_lb : -(G : Int) * (G : Int) * (G : Int) * (S_tot * S_tot * S_tot * S_tot) <=
      25 * ((H : Int) * (H : Int)) * T4_mix H G g := by
    have hT2 := m03_mixed_factor_quadratic_interference_bound H G hH hG g
    have hvar_nn : 0 <= varSum :=
      intFinSum_nonneg H (fun _ _ => intFinSum_nonneg G (fun _ _ => int_sq_nonneg _))
    have habs : -((G : Int) * (varSum * varSum)) <= T4_mix H G g := by
      by_cases hle : -((G : Int) * (varSum * varSum)) <= T4_mix H G g
      · exact hle
      · exfalso
        have hGv_nn : 0 <= (G : Int) * (varSum * varSum) :=
          Int.mul_nonneg (by omega : (0 : Int) <= G) (int_sq_nonneg varSum)
        have hdiff_pos : 0 < (-T4_mix H G g) - (G : Int) * (varSum * varSum) := by omega
        have hsum_pos : 0 < (-T4_mix H G g) + (G : Int) * (varSum * varSum) := by omega
        have hprod_pos : 0 < ((-T4_mix H G g) - (G : Int) * (varSum * varSum)) *
                             ((-T4_mix H G g) + (G : Int) * (varSum * varSum)) :=
          Int.mul_pos hdiff_pos hsum_pos
        have hT2' : T4_mix H G g * T4_mix H G g <=
            ((G : Int) * (varSum * varSum)) * ((G : Int) * (varSum * varSum)) := hT2
        grind
    have hsq_v := Int.mul_le_mul hvar_le hvar_le
      (Int.mul_nonneg (by omega : (0 : Int) <= 5 * (H : Int)) hvar_nn)
      (Int.mul_nonneg (by omega : (0 : Int) <= G) (int_sq_nonneg S_tot))
    have hmulG := Int.mul_le_mul_of_nonneg_left hsq_v (by omega : (0 : Int) <= G)
    have hmul25 := Int.mul_le_mul_of_nonneg_left habs
      (Int.mul_nonneg (by omega : (0 : Int) <= 25) (int_sq_nonneg (H : Int)))
    grind
  have hT4lin_lb : 432 * (S_tot * S_tot * S_tot * S_tot) <= 625 * ((H : Int) * (H : Int)) * T4_lin H a := by
    let B := (G : Int) * M_cap
    have hie : B * B * B * (4 * (H : Int) * S_tot - 3 * ((H : Int) * (H : Int)) * B) <= T4_lin H a := by
      unfold T4_lin
      have hpt : ∀ u v, u < H → v < H →
          B * B * B * (a u + a ((u + v) % H) + a ((u + 2 * v) % H) + a ((u + 3 * v) % H) - 3 * B) <=
          a u * a ((u + v) % H) * a ((u + 2 * v) % H) * a ((u + 3 * v) % H) := fun u v hu _ =>
        quad_incl_excl_box B _ _ _ _
          (ha_bounds u hu) (ha_bounds _ (Nat.mod_lt _ hH))
          (ha_bounds _ (Nat.mod_lt _ hH)) (ha_bounds _ (Nat.mod_lt _ hH))
      have hsum := intFinSum_mono H (fun u hu => intFinSum_mono H (fun v hv => hpt u v hu hv))
      have hrow_sum : ∀ k, intFinSum (fun u => intFinSum (fun v => a ((u + k * v) % H)) H) H =
          (H : Int) * S_tot := by
        intro k
        rw [intFinSum_swap]
        have hv : ∀ v, v < H → intFinSum (fun u => a ((u + k * v) % H)) H = S_tot := fun v _ =>
          intFinSum_mod_add H (k * v) hH a
        rw [intFinSum_congr H hv, intFinSum_const]
      have hlhs : intFinSum (fun u => intFinSum (fun v =>
            B * B * B * (a u + a ((u + v) % H) + a ((u + 2 * v) % H) + a ((u + 3 * v) % H) - 3 * B)) H) H =
          B * B * B * (4 * (H : Int) * S_tot - 3 * ((H : Int) * (H : Int)) * B) := by
        rw [intFinSum_congr H (fun _ _ => intFinSum_mul_left (B * B * B) _ H), intFinSum_mul_left]
        congr 1
        rw [intFinSum_congr H (fun _ _ => by
              rw [intFinSum_sub, intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_const]),
            intFinSum_sub, intFinSum_add, intFinSum_add, intFinSum_add, intFinSum_const]
        have r0 : intFinSum (fun u => (H : Int) * a u) H = (H : Int) * S_tot := by
          rw [intFinSum_mul_left]
          rfl
        have r1 := hrow_sum 1
        simp only [Nat.one_mul] at r1
        have r2 := hrow_sum 2
        have r3 := hrow_sum 3
        rw [r0, r1, r2, r3, intFinSum_const]
        grind
      rw [hlhs] at hsum
      exact hsum
    let U := (H : Int) * B - S_tot
    have hU_nn : 0 <= U := by
      show 0 <= (H : Int) * ((G : Int) * M_cap) - S_tot
      grind
    have h5U : 5 * U <= S_tot := by
      show 5 * ((H : Int) * ((G : Int) * M_cap) - S_tot) <= S_tot
      grind
    have hpoly : 432 * (S_tot * S_tot * S_tot * S_tot) <=
        625 * ((H : Int) * (H : Int)) *
          (B * B * B * (4 * (H : Int) * S_tot - 3 * ((H : Int) * (H : Int)) * B)) := by
      have hid : ((H : Int) * (H : Int)) *
          (B * B * B * (4 * (H : Int) * S_tot - 3 * ((H : Int) * (H : Int)) * B)) =
          S_tot * S_tot * S_tot * S_tot - 6 * (S_tot * S_tot) * (U * U) -
          8 * S_tot * (U * U * U) - 3 * (U * U * U * U) := by
        have hHB : (H : Int) * B = S_tot + U := by
          show (H : Int) * B = S_tot + ((H : Int) * B - S_tot)
          omega
        grind
      have hU2 : 25 * (U * U) <= S_tot * S_tot := by
        have hmul := Int.mul_le_mul h5U h5U (by omega) hS_nn
        grind
      have hU3 : 125 * (U * U * U) <= S_tot * S_tot * S_tot := by
        have h25U2_nn : 0 <= 25 * (U * U) := Int.mul_nonneg (by omega) (int_sq_nonneg U)
        have hmul := Int.mul_le_mul hU2 h5U (by omega) (int_sq_nonneg S_tot)
        grind
      have hU4 : 625 * (U * U * U * U) <= S_tot * S_tot * S_tot * S_tot := by
        have hS3_nn : 0 <= S_tot * S_tot * S_tot := Int.mul_nonneg (int_sq_nonneg S_tot) hS_nn
        have hmul := Int.mul_le_mul hU3 h5U (by omega) hS3_nn
        grind
      have ht2 := Int.mul_le_mul_of_nonneg_left hU2
        (Int.mul_nonneg (by omega : (0 : Int) <= 150) (int_sq_nonneg S_tot))
      have ht3 := Int.mul_le_mul_of_nonneg_left hU3
        (Int.mul_nonneg (by omega : (0 : Int) <= 40) hS_nn)
      have ht4 := Int.mul_le_mul_of_nonneg_left hU4 (by omega : (0 : Int) <= 3)
      rw [Int.mul_assoc 625, hid]
      grind
    have hmul := Int.mul_le_mul_of_nonneg_left hie
      (Int.mul_nonneg (by omega : (0 : Int) <= 625) (int_sq_nonneg (H : Int)))
    exact Int.le_trans hpoly hmul
  have hdec := m03_mixed_factor_exact_16term_orthogonal_decomp H G inv3 hG hinv3 f
  have hG3_nn : 0 <= (G : Int) * (G : Int) * (G : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hlin_scaled := Int.mul_le_mul_of_nonneg_left hT4lin_lb hG3_nn
  have hg_scaled := Int.mul_le_mul_of_nonneg_left hT4g_lb (by omega : (0 : Int) <= 25)
  have hcomb : 407 * ((G : Int) * (G : Int) * (G : Int)) * (S_tot * S_tot * S_tot * S_tot) <=
      625 * ((H : Int) * (H : Int)) * ((G : Int) * (G : Int) * (G : Int) * (G : Int)) * T4_mix H G f := by
    have hmul_dec := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq hdec.symm)
      (Int.mul_nonneg (by omega : (0 : Int) <= 625) (int_sq_nonneg (H : Int)))
    grind
  have hG3_pos : 0 < (G : Int) * (G : Int) * (G : Int) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  by_cases hle : 407 * (S_tot * S_tot * S_tot * S_tot) <= 625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : 625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f <
                  407 * (S_tot * S_tot * S_tot * S_tot)) hG3_pos
    grind

/-- **MAIN THEOREM 4 (UNCONDITIONAL `1.20x` MULTIPLICATIVE MIXED-ATOM INCREMENT FOR `M03`)**:
    For EVERY nonnegative mixed linear-quadratic factor model `f : H × G → Z_{>= 0}` (`gcd(G, 3) = 1`)
    with 4-AP deficiency `625 * H^2 * G * T4_mix H G f < 407 * S_tot^4`:
    there EXISTS an explicit mixed atom `(u0, t0) ∈ H × G` achieving
    `6 * S_tot < 5 * H * G * f u0 t0` (`> 1.20 * α`). -/
theorem m03_mixed_factor_120x_multiplicative_atom_increment (H G inv3 : Nat) (hH : 0 < H) (hG : 0 < G)
    (hinv3 : (3 * inv3) % G = 1) (f : Nat → Nat → Int)
    (hnn : ∀ u t, u < H → t < G → 0 <= f u t)
    (hdef : 625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f <
            407 * (intFinSum (fun u => intFinSum (fun t => f u t) G) H *
                   intFinSum (fun u => intFinSum (fun t => f u t) G) H *
                   intFinSum (fun u => intFinSum (fun t => f u t) G) H *
                   intFinSum (fun u => intFinSum (fun t => f u t) G) H)) :
    ∃ u0 t0, u0 < H ∧ t0 < G ∧
      6 * intFinSum (fun u => intFinSum (fun t => f u t) G) H < 5 * (H : Int) * (G : Int) * f u0 t0 := by
  let S_tot := intFinSum (fun u => intFinSum (fun t => f u t) G) H
  have hex_max1 : ∀ (h : Nat → Int) K, 0 < K → ∃ i0, i0 < K ∧ ∀ i, i < K → h i <= h i0 := by
    intro h K
    induction K with
    | zero => intro h0; omega
    | succ q ih =>
      intro _
      cases q with
      | zero =>
        refine ⟨0, by omega, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact Int.le_refl _
      | succ r =>
        match ih (by omega) with
        | ⟨i0, hi0, hle0⟩ =>
          by_cases hcmp : h i0 <= h (r + 1)
          · refine ⟨r + 1, by omega, fun i hi => ?_⟩
            by_cases he : i = r + 1
            · subst he
              exact Int.le_refl _
            · exact Int.le_trans (hle0 i (by omega)) hcmp
          · refine ⟨i0, by omega, fun i hi => ?_⟩
            by_cases he : i = r + 1
            · subst he
              omega
            · exact hle0 i (by omega)
  have hex_max2 : ∀ K, 0 < K → ∃ u0 t0, u0 < K ∧ t0 < G ∧ ∀ u t, u < K → t < G → f u t <= f u0 t0 := by
    intro K
    induction K with
    | zero => intro h0; omega
    | succ q ih =>
      intro _
      cases q with
      | zero =>
        match hex_max1 (f 0) G hG with
        | ⟨t0, ht0, hle0⟩ =>
          refine ⟨0, t0, by omega, ht0, fun u t hu ht => ?_⟩
          have hu0 : u = 0 := by omega
          subst hu0
          exact hle0 t ht
      | succ r =>
        match ih (by omega), hex_max1 (f (r + 1)) G hG with
        | ⟨u0, t0, hu0, ht0, hle0⟩, ⟨t1, ht1, hle1⟩ =>
          by_cases hcmp : f u0 t0 <= f (r + 1) t1
          · refine ⟨r + 1, t1, by omega, ht1, fun u t hu ht => ?_⟩
            by_cases he : u = r + 1
            · subst he
              exact hle1 t ht
            · exact Int.le_trans (hle0 u t (by omega) ht) hcmp
          · refine ⟨u0, t0, by omega, ht0, fun u t hu ht => ?_⟩
            by_cases he : u = r + 1
            · subst he
              exact Int.le_trans (hle1 t ht) (by omega)
            · exact hle0 u t (by omega) ht
  match hex_max2 H hH with
  | ⟨u0, t0, hu0, ht0, hmax⟩ =>
    refine ⟨u0, t0, hu0, ht0, ?_⟩
    by_cases hlt : 6 * S_tot < 5 * (H : Int) * (G : Int) * f u0 t0
    · exact hlt
    · exfalso
      have hsp : 5 * (H : Int) * (G : Int) * f u0 t0 <= 6 * S_tot := by omega
      have hmix := m03_mixed_factor_spreadness_implies_4ap_mixing H G inv3 hH hG hinv3 f (f u0 t0)
        (fun u t hu ht => ⟨hnn u t hu ht, hmax u t hu ht⟩) hsp
      omega

/-! ### Part 5: Supplementary Constant-Fiber Bridge & Explicit Non-Vacuity Witnesses -/

/-- Exact evaluation of `T4_mix` on any fiber-constant function `f u t = a u`:
    `T4_mix H G (fun u _ => a u) = G^3 * T4_lin H a`. -/
theorem m03_mixed_factor_const_fiber_eval (H G : Nat) (a : Nat → Int) :
    T4_mix H G (fun u _ => a u) = ((G : Int) * (G : Int) * (G : Int)) * T4_lin H a := by
  unfold T4_mix T4_lin
  rw [← intFinSum_mul_left]
  apply intFinSum_congr H
  intro u _
  rw [← intFinSum_mul_left]
  apply intFinSum_congr H
  intro v _
  rw [intFinSum_congr G (fun _ _ => by
        rw [intFinSum_congr G (fun _ _ => intFinSum_const _ G), intFinSum_const]),
      intFinSum_const]
  grind

/-- Non-vacuity witness for `m03_mixed_factor_spreadness_implies_4ap_mixing`:
    on `H = 1, G = 2` (`inv3 = 1`), the non-constant spread function `f(0, 0) = 6, f(0, 1) = 4`
    with `M_cap = 6` attains the exact spreadness boundary `5 * H * G * M_cap = 60 = 6 * S_tot`
    and satisfies `T4_mix = 5008` and `407 * S_tot^4 <= 625 * H^2 * G * T4_mix`. -/
theorem nonvacuity_m03_spreadness_mixing :
    ∃ (H G inv3 : Nat) (f : Nat → Nat → Int) (M_cap : Int),
      0 < H ∧ 0 < G ∧ (3 * inv3) % G = 1 ∧
      (∀ u t, u < H → t < G → 0 <= f u t ∧ f u t <= M_cap) ∧
      5 * (H : Int) * (G : Int) * M_cap <= 6 * intFinSum (fun u => intFinSum (fun t => f u t) G) H ∧
      407 * (intFinSum (fun u => intFinSum (fun t => f u t) G) H *
             intFinSum (fun u => intFinSum (fun t => f u t) G) H *
             intFinSum (fun u => intFinSum (fun t => f u t) G) H *
             intFinSum (fun u => intFinSum (fun t => f u t) G) H) <=
        625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f := by
  let f : Nat → Nat → Int := fun _ t => if t = 0 then 6 else 4
  have hH : 0 < 1 := by omega
  have hG : 0 < 2 := by omega
  have hinv3 : (3 * 1) % 2 = 1 := by decide
  have hbounds : ∀ u t, u < 1 → t < 2 → 0 <= f u t ∧ f u t <= 6 := by
    intro u t _ _
    show 0 <= (if t = 0 then (6 : Int) else 4) ∧ (if t = 0 then (6 : Int) else 4) <= 6
    split <;> omega
  have hS : intFinSum (fun u => intFinSum (fun t => f u t) 2) 1 = 10 := by decide
  have hspread : 5 * (1 : Int) * (2 : Int) * 6 <= 6 * intFinSum (fun u => intFinSum (fun t => f u t) 2) 1 := by
    rw [hS]
    omega
  exact ⟨1, 2, 1, f, 6, hH, hG, hinv3, hbounds, hspread,
    m03_mixed_factor_spreadness_implies_4ap_mixing 1 2 1 hH hG hinv3 f 6 hbounds hspread⟩

/-- Non-vacuity witness for `m03_mixed_factor_120x_multiplicative_atom_increment`:
    lifting the 4-AP-free 6-element subset `{0, 1, 2, 4, 5, 7} ⊆ Z/11Z` constantly along
    `G = 2` (`inv3 = 1`) satisfies all hypotheses with `S_tot = 12`, `T4_mix = 48`, and
    `625 * 11^2 * 2 * 48 = 7,260,000 < 8,439,552 = 407 * 12^4`, yielding a `> 1.20x` atom. -/
theorem nonvacuity_m03_120x_atom_increment :
    ∃ (H G inv3 : Nat) (f : Nat → Nat → Int),
      0 < H ∧ 0 < G ∧ (3 * inv3) % G = 1 ∧
      (∀ u t, u < H → t < G → 0 <= f u t) ∧
      625 * ((H : Int) * (H : Int)) * (G : Int) * T4_mix H G f <
        407 * (intFinSum (fun u => intFinSum (fun t => f u t) G) H *
               intFinSum (fun u => intFinSum (fun t => f u t) G) H *
               intFinSum (fun u => intFinSum (fun t => f u t) G) H *
               intFinSum (fun u => intFinSum (fun t => f u t) G) H) ∧
      (∃ u0 t0, u0 < H ∧ t0 < G ∧
        6 * intFinSum (fun u => intFinSum (fun t => f u t) G) H < 5 * (H : Int) * (G : Int) * f u0 t0) := by
  let a : Nat → Int := fun u =>
    if u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 then 1 else 0
  let f : Nat → Nat → Int := fun u _ => a u
  have hH : 0 < 11 := by omega
  have hG : 0 < 2 := by omega
  have hinv3 : (3 * 1) % 2 = 1 := by decide
  have hnn : ∀ u t, u < 11 → t < 2 → 0 <= f u t := by
    intro u _ _ _
    show 0 <= (if u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 then (1 : Int) else 0)
    split <;> omega
  have hS : intFinSum (fun u => intFinSum (fun t => f u t) 2) 11 = 12 := by decide
  have hTlin : T4_lin 11 a = 6 := by decide
  have hTmix : T4_mix 11 2 f = 48 := by
    have he := m03_mixed_factor_const_fiber_eval 11 2 a
    rw [hTlin] at he
    exact he
  have hdef : 625 * ((11 : Int) * (11 : Int)) * (2 : Int) * T4_mix 11 2 f <
      407 * (intFinSum (fun u => intFinSum (fun t => f u t) 2) 11 *
             intFinSum (fun u => intFinSum (fun t => f u t) 2) 11 *
             intFinSum (fun u => intFinSum (fun t => f u t) 2) 11 *
             intFinSum (fun u => intFinSum (fun t => f u t) 2) 11) := by
    rw [hS, hTmix]
    omega
  exact ⟨11, 2, 1, f, hH, hG, hinv3, hnn, hdef,
    m03_mixed_factor_120x_multiplicative_atom_increment 11 2 1 hH hG hinv3 f hnn hdef⟩

end Erdos142.M03MixedFactorSpreadness120x
