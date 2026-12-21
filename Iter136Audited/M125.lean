set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M125 — 1D Subgroup Intersection Codimension Subadditivity and Skew-Kernel Codimension Budget on `F_5^n`

- **Original atlas filename:** `M03_2D_SymplecticRank_BilinearQuadLiftCore.lean`
- **Namespace:** `Erdos142.M03_2DSymplecticQuadLift`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to eleven tactic and API compatibility issues (and two unused
hypothesis warnings in `f5Neg_add`, where the identity holds without `< 5 ^ n`):
1. `intFinSum_swap` (base case `0, k`): `simp only [intFinSum]` reduced the inner sum
   to `0` before `rw [ihr]` could match; replaced with `simp only [intFinSum]; rw [intFinSum_zero]`.
2. `intFinSum_indicator`: inline `; simp [this]` parsed inside `by omega`, and
   `intFinSum_congr` left its target function unconstrained; replaced with an explicit
   `calc` rewrite to `intFinSum (fun _ => (0 : Int)) M`.
3. `intFinSum_base5_split`: inline `; rw [he]` parsed inside `have he := by omega`;
   separated tactics onto distinct lines.
4. `f5Add_zero_right` (base case `0`): `f5Add 0 x 0` was not unfolded before `omega`.
5. `f5Add_assoc`: `unfold f5Add` left inner `f5Add (n + 1)` terms folded; restated
   the modulo/division helper equalities directly on `f5Add (n + 1)` via `show`.
6. `f5Add_neg_self`: redundant `; simp` after `rw [h0]` had already closed the goal.
7. `intFinSum_f5_translate`: `unfold f5Add` unfolded both sides of `hre`; restricted to
   the left-hand side via `show`.
8. `m03_subgroup_intersection_codim_subadd`: a redundant `← f5Add_assoc` in `hsub`
   failed to match, and `intFinSum_congr` in the empty-fiber branch left its target
   function unconstrained; repaired with `f5Add_comm` + `← f5Add_assoc` and an
   explicit `calc` step to `intFinSum (fun _ => (0 : Int)) (5 ^ n)`.
9. `m03_kernel_skew_is_subgroup1D`: `dsimp at h2` made no progress because `congrArg`
   already beta-reduced the equality, and `f5Sub` needed unfolding before `f5Add_neg_self`.
10. `m03_symmetric_subspace_codim_budget`: `Int.ofNat_pos.mpr` is `Int.natCast_pos.mpr`
    in Lean 4.36.0, and `omega` could not discharge `0 ≤ ((5 ^ (c1 + rk) : Nat) : Int)`
    without `Int.natCast_nonneg`.

No mathematical defects were found in any of the 27 original theorem statements. All 27
original theorems are preserved verbatim without weakening and machine-checked in
standalone zero-import Lean 4.36.0 Core, accompanied by two supplementary non-vacuity
and sharpness theorems (`nonvacuity_m03_symmetric_subspace_codim_budget_all_n` for all
`n : Nat`, and `nonvacuity_m03_symmetric_subspace_codim_budget_f5_3_sharp` exhibiting a
genuine non-symmetric `f5Dot`-adjoint pair `(M, MT)` on `F_5^3` with `c1 = 1`, `rk = 2`,
and tight equality `125 = 5^(1 + 2) * 1`).

**Exact formal boundary:** This module machine-checks (1) finite-sum algebra over `Int`
and base-5 digitwise group/dot-product laws on `F_5^n`, including exact translation
invariance `intFinSum_f5_translate`; (2) exact subgroup intersection codimension
subadditivity `card1D n V * card1D n W ≤ 5^n * card1D n (inter1D V W)` for all
subgroups `V, W ≤ F_5^n` via fiber counting (`m03_subgroup_intersection_codim_subadd`);
(3) subgroup certification of the skew kernel `ker(M - MT)` for arbitrary additive maps
`M, MT : F_5^n → F_5^n` (`m03_kernel_skew_is_subgroup1D`); and (4) the conditional
additive codimension budget `5^n ≤ 5^(c1 + rk) * card1D n (V1 ∩ ker(M - MT))`
(`m03_symmetric_subspace_codim_budget`). Despite the original draft's filename and
heading mentioning "SymplecticRank", "BilinearQuadLift", and "Theorems 1–4", this
standalone file does not formalize a quadratic phase lift, bilinear-to-quadratic
symmetrization, symplectic rank extraction from Gowers `U^3` norms, or any density bound
for Erdős Problem #142.
-/

namespace Erdos142.M03_2DSymplecticQuadLift

/-! ### Part 1: Finite Sums over `Int` & `F_5^n` Group/Dot Arithmetic -/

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
    simp only [intFinSum]
    rw [intFinSum_const c k]
    push_cast
    grind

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

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) =
        intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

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

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    unfold f5Neg
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    unfold f5Add
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdiv := Nat.div_add_mod x 5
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
      show ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
      show ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : f5Add (n + 1) y z % 5 = (y % 5 + z % 5) % 5 := by
      show ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : f5Add (n + 1) y z / 5 = f5Add n (y / 5) (z / 5) := by
      show ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    unfold f5Add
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
      cases h : x % 5 with
      | zero => simp
      | succ r =>
        cases r with
        | zero => simp
        | succ r2 =>
          cases r2 with
          | zero => simp
          | succ r3 =>
            cases r3 with
            | zero => simp
            | succ r4 => omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Neg_add (n a b : Nat) (ha : a < 5 ^ n) (hb : b < 5 ^ n) :
    f5Neg n (f5Add n a b) = f5Add n (f5Neg n a) (f5Neg n b) := by
  have _ := ha
  have _ := hb
  have h1 : f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b)) = 0 := by
    rw [f5Add_assoc, ← f5Add_assoc n b (f5Neg n a), f5Add_comm n b (f5Neg n a),
        f5Add_assoc n (f5Neg n a) b (f5Neg n b), f5Add_neg_self,
        f5Add_zero_right n _ (f5Neg_lt n a), f5Add_neg_self]
  have h2 : f5Add n (f5Neg n (f5Add n a b))
      (f5Add n (f5Add n a b) (f5Add n (f5Neg n a) (f5Neg n b))) = f5Neg n (f5Add n a b) := by
    rw [h1, f5Add_zero_right n _ (f5Neg_lt n _)]
  rw [← f5Add_assoc, f5Add_comm n (f5Neg n _) _, f5Add_neg_self, f5Add_comm,
      f5Add_zero_right n _ (f5Add_lt n _ _)] at h2
  exact h2.symm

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

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        show ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) =
          (r + a % 5) % 5 + 5 * f5Add n q (a / 5)
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ => simp [intFinSum]; omega
      | ⟨2, _⟩ => simp [intFinSum]; omega
      | ⟨3, _⟩ => simp [intFinSum]; omega
      | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

/-! ### Part 2: 1D Subgroups, Codimension Subadditivity, Skew Kernels, and Additive Codimension Budget -/

structure IsSubgroup1D (n : Nat) (V : Nat → Bool) : Prop where
  zero_mem : V 0 = true
  add_mem  : ∀ x y, x < 5 ^ n → y < 5 ^ n → V x = true → V y = true → V (f5Add n x y) = true
  neg_mem  : ∀ x, x < 5 ^ n → V x = true → V (f5Neg n x) = true

def card1D (n : Nat) (V : Nat → Bool) : Int :=
  intFinSum (fun x => if V x then 1 else 0) (5 ^ n)

def inter1D (V W : Nat → Bool) (x : Nat) : Bool := V x && W x

theorem isSubgroup1D_inter (n : Nat) (V W : Nat → Bool)
    (hV : IsSubgroup1D n V) (hW : IsSubgroup1D n W) :
    IsSubgroup1D n (inter1D V W) := by
  refine ⟨by unfold inter1D; simp [hV.zero_mem, hW.zero_mem], ?_, ?_⟩
  · intro x y hx hy h1 h2
    unfold inter1D at h1 h2 ⊢
    simp only [Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨hV.add_mem x y hx hy h1.1 h2.1, hW.add_mem x y hx hy h1.2 h2.2⟩
  · intro x hx h1
    unfold inter1D at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨hV.neg_mem x hx h1.1, hW.neg_mem x hx h1.2⟩

/-- **MAIN THEOREM 1 (EXACT ZERO-MATRIX SUBGROUP INTERSECTION CODIMENSION SUBADDITIVITY ON `F_5^n`)**:
    For EVERY `n : Nat` and ANY two subgroups `V, W <= F_5^n`:
      `card1D n V * card1D n W <= 5^n * card1D n (inter1D V W)`. -/
theorem m03_subgroup_intersection_codim_subadd (n : Nat) (V W : Nat → Bool)
    (hV : IsSubgroup1D n V) (hW : IsSubgroup1D n W) :
    card1D n V * card1D n W <= ((5 ^ n : Nat) : Int) * card1D n (inter1D V W) := by
  let fiber : Nat → Int := fun x =>
    intFinSum (fun v => if V v && W (f5Sub n x v) then 1 else 0) (5 ^ n)
  have hsum_eq : intFinSum fiber (5 ^ n) = card1D n V * card1D n W := by
    unfold fiber
    rw [intFinSum_swap]
    have hv : ∀ v, v < 5 ^ n →
        intFinSum (fun x => if V v && W (f5Sub n x v) then (1 : Int) else 0) (5 ^ n) =
        (if V v then 1 else 0) * card1D n W := by
      intro v _
      cases hVv : V v
      · simp [intFinSum_zero]
      · simp only [Bool.true_and, ite_true, Int.one_mul]
        unfold f5Sub card1D
        exact intFinSum_f5_translate (fun u => if W u then 1 else 0) n (f5Neg n v)
    rw [intFinSum_congr (5 ^ n) hv, intFinSum_mul_right]
    rfl
  have hfib_le : ∀ x, x < 5 ^ n → fiber x <= card1D n (inter1D V W) := by
    intro x _
    by_cases hex : (List.range (5 ^ n)).any (fun v => V v && W (f5Sub n x v)) = true
    · rw [List.any_eq_true] at hex
      match hex with
      | ⟨v0, hv0m, hvw0⟩ =>
        have hv0 := List.mem_range.mp hv0m
        simp only [Bool.and_eq_true] at hvw0
        unfold fiber
        rw [← intFinSum_f5_translate (fun v => if V v && W (f5Sub n x v) then (1 : Int) else 0) n v0]
        unfold card1D inter1D
        have hiff : ∀ u, u < 5 ^ n →
            (V (f5Add n u v0) && W (f5Sub n x (f5Add n u v0))) = (V u && W u) := by
          intro u hu
          have h1 : V (f5Add n u v0) = V u := by
            cases hVu : V u
            · cases hVuv : V (f5Add n u v0)
              · rfl
              · exfalso
                have hmem := hV.add_mem (f5Add n u v0) (f5Neg n v0) (f5Add_lt n u v0)
                  (f5Neg_lt n v0) hVuv (hV.neg_mem v0 hv0 hvw0.1)
                rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n u hu, hVu] at hmem
                cases hmem
            · exact hV.add_mem u v0 hu hv0 hVu hvw0.1
          have hsub : f5Sub n x (f5Add n u v0) = f5Sub n (f5Sub n x v0) u := by
            unfold f5Sub
            rw [f5Neg_add n u v0 hu hv0, f5Add_comm n (f5Neg n u) (f5Neg n v0), ← f5Add_assoc]
          have h2 : W (f5Sub n x (f5Add n u v0)) = W u := by
            rw [hsub]
            cases hWu : W u
            · cases hWx : W (f5Sub n (f5Sub n x v0) u)
              · rfl
              · exfalso
                have hn := hW.neg_mem (f5Sub n (f5Sub n x v0) u) (f5Add_lt n _ _) hWx
                have hadd := hW.add_mem (f5Sub n x v0)
                  (f5Neg n (f5Sub n (f5Sub n x v0) u)) (f5Add_lt n _ _) (f5Neg_lt n _) hvw0.2 hn
                have hsimp : f5Add n (f5Sub n x v0) (f5Neg n (f5Sub n (f5Sub n x v0) u)) = u := by
                  unfold f5Sub
                  rw [f5Neg_add n (f5Add n x (f5Neg n v0)) (f5Neg n u)
                        (f5Add_lt n _ _) (f5Neg_lt n u),
                      ← f5Add_assoc, f5Add_neg_self, f5Add_comm n 0]
                  have hnn : f5Neg n (f5Neg n u) = u := by
                    have h0 : f5Add n (f5Neg n (f5Neg n u)) (f5Add n (f5Neg n u) u) =
                        f5Neg n (f5Neg n u) := by
                      rw [f5Add_comm n (f5Neg n u) u, f5Add_neg_self,
                          f5Add_zero_right n _ (f5Neg_lt n _)]
                    rw [← f5Add_assoc, f5Add_comm n (f5Neg n (f5Neg n u)), f5Add_neg_self,
                        f5Add_comm, f5Add_zero_right n u hu] at h0
                    exact h0.symm
                  rw [hnn, f5Add_zero_right n u hu]
                rw [hsimp, hWu] at hadd
                cases hadd
            · exact hW.add_mem (f5Sub n x v0) (f5Neg n u) (f5Add_lt n _ _) (f5Neg_lt n u)
                hvw0.2 (hW.neg_mem u hu hWu)
          rw [h1, h2]
        rw [intFinSum_congr (5 ^ n) (fun u hu => by rw [hiff u hu])]
        exact Int.le_refl _
    · have hf0 : fiber x = 0 := by
        unfold fiber
        calc intFinSum (fun v => if (V v && W (f5Sub n x v)) = true then (1 : Int) else 0) (5 ^ n)
            = intFinSum (fun _ => (0 : Int)) (5 ^ n) :=
                intFinSum_congr (5 ^ n) (fun v hv => by
                  cases hvw : (V v && W (f5Sub n x v))
                  · simp
                  · exfalso
                    exact hex (List.any_eq_true.mpr ⟨v, List.mem_range.mpr hv, hvw⟩))
          _ = 0 := intFinSum_zero (5 ^ n)
      rw [hf0]
      unfold card1D
      have hnn : ∀ i, i < 5 ^ n → (0 : Int) <= if inter1D V W i then 1 else 0 :=
        fun i _ => by cases inter1D V W i <;> simp
      have hm := intFinSum_mono (5 ^ n) hnn
      rw [intFinSum_zero] at hm
      exact hm
  rw [← hsum_eq]
  have hm := intFinSum_mono (5 ^ n) hfib_le
  rw [intFinSum_const] at hm
  exact hm

def kerSkew1D (n : Nat) (M MT : Nat → Nat) (x : Nat) : Bool :=
  decide (f5Sub n (M x) (MT x) = 0)

/-- **MAIN THEOREM 2 (SKEW-KERNEL SUBGROUP CERTIFICATION ON `F_5^n`)**:
    For ANY additive maps `M, MT : F_5^n → F_5^n`, `kerSkew1D n M MT` is a bona fide `IsSubgroup1D n`. -/
theorem m03_kernel_skew_is_subgroup1D (n : Nat) (M MT : Nat → Nat)
    (hM_lt : ∀ x, x < 5 ^ n → M x < 5 ^ n) (hMT_lt : ∀ x, x < 5 ^ n → MT x < 5 ^ n)
    (hM_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y)) :
    IsSubgroup1D n (kerSkew1D n M MT) := by
  have hM0 : M 0 = 0 := by
    have h1 := hM_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [f5Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
    have h2 := congrArg (fun u => f5Sub n u (M 0)) h1
    rw [f5Add_sub_cancel n (M 0) (M 0) (hM_lt 0 (Nat.pow_pos (by omega)))] at h2
    unfold f5Sub at h2
    rw [f5Add_neg_self] at h2
    exact h2.symm
  have hMT0 : MT 0 = 0 := by
    have h1 := hMT_add 0 0 (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [f5Add_zero_right n 0 (Nat.pow_pos (by omega))] at h1
    have h2 := congrArg (fun u => f5Sub n u (MT 0)) h1
    rw [f5Add_sub_cancel n (MT 0) (MT 0) (hMT_lt 0 (Nat.pow_pos (by omega)))] at h2
    unfold f5Sub at h2
    rw [f5Add_neg_self] at h2
    exact h2.symm
  have hM_neg : ∀ x, x < 5 ^ n → M (f5Neg n x) = f5Neg n (M x) := by
    intro x hx
    have h1 := hM_add x (f5Neg n x) hx (f5Neg_lt n x)
    rw [f5Add_neg_self, hM0] at h1
    have h2 : f5Add n (f5Neg n (M x)) (f5Add n (M x) (M (f5Neg n x))) = f5Neg n (M x) := by
      rw [← h1, f5Add_zero_right n _ (f5Neg_lt n _)]
    rw [← f5Add_assoc, f5Add_comm n (f5Neg n (M x)), f5Add_neg_self, f5Add_comm,
        f5Add_zero_right n _ (hM_lt _ (f5Neg_lt n x))] at h2
    exact h2
  have hMT_neg : ∀ x, x < 5 ^ n → MT (f5Neg n x) = f5Neg n (MT x) := by
    intro x hx
    have h1 := hMT_add x (f5Neg n x) hx (f5Neg_lt n x)
    rw [f5Add_neg_self, hMT0] at h1
    have h2 : f5Add n (f5Neg n (MT x)) (f5Add n (MT x) (MT (f5Neg n x))) = f5Neg n (MT x) := by
      rw [← h1, f5Add_zero_right n _ (f5Neg_lt n _)]
    rw [← f5Add_assoc, f5Add_comm n (f5Neg n (MT x)), f5Add_neg_self, f5Add_comm,
        f5Add_zero_right n _ (hMT_lt _ (f5Neg_lt n x))] at h2
    exact h2
  have hiff : ∀ x, x < 5 ^ n → (f5Sub n (M x) (MT x) = 0 ↔ M x = MT x) := fun x hx =>
    ⟨fun h0 => by
      have hcancel := f5Sub_add_cancel n (M x) (MT x) (hM_lt x hx)
      rw [h0, f5Add_comm, f5Add_zero_right n _ (hMT_lt x hx)] at hcancel
      exact hcancel.symm,
     fun he => by rw [he]; exact f5Add_neg_self n _⟩
  refine ⟨by unfold kerSkew1D; rw [decide_eq_true_eq, hM0, hMT0]; exact f5Add_neg_self n 0, ?_, ?_⟩
  · intro x y hx hy hkx hky
    unfold kerSkew1D at hkx hky ⊢
    rw [decide_eq_true_eq] at hkx hky ⊢
    rw [hiff (f5Add n x y) (f5Add_lt n x y), hM_add x y hx hy, hMT_add x y hx hy,
        (hiff x hx).mp hkx, (hiff y hy).mp hky]
  · intro x hx hkx
    unfold kerSkew1D at hkx ⊢
    rw [decide_eq_true_eq] at hkx ⊢
    rw [hiff (f5Neg n x) (f5Neg_lt n x), hM_neg x hx, hMT_neg x hx, (hiff x hx).mp hkx]

/-- **MAIN THEOREM 3 (ADDITIVE CODIMENSION BUDGET FOR `V_sym = V1 ∩ ker(M - MT)`)**:
    If `5^n <= 5^{c1} * |V1|` and `5^n <= 5^{rk} * |ker(M - MT)|`, then `V_sym := inter1D V1 (kerSkew1D n M MT)`
    is a bona fide subgroup of `F_5^n` obeying `5^n <= 5^{c1 + rk} * card1D n V_sym`. -/
theorem m03_symmetric_subspace_codim_budget (n c1 rk : Nat) (V1 : Nat → Bool) (M MT : Nat → Nat)
    (hV1 : IsSubgroup1D n V1)
    (hM_lt : ∀ x, x < 5 ^ n → M x < 5 ^ n) (hMT_lt : ∀ x, x < 5 ^ n → MT x < 5 ^ n)
    (hM_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y))
    (hMT_add : ∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y))
    (hc1 : ((5 ^ n : Nat) : Int) <= ((5 ^ c1 : Nat) : Int) * card1D n V1)
    (hrk : ((5 ^ n : Nat) : Int) <= ((5 ^ rk : Nat) : Int) * card1D n (kerSkew1D n M MT)) :
    let V_sym := inter1D V1 (kerSkew1D n M MT)
    IsSubgroup1D n V_sym ∧ ((5 ^ n : Nat) : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) * card1D n V_sym := by
  intro V_sym
  have hK := m03_kernel_skew_is_subgroup1D n M MT hM_lt hMT_lt hM_add hMT_add
  refine ⟨isSubgroup1D_inter n V1 (kerSkew1D n M MT) hV1 hK, ?_⟩
  have hinter := m03_subgroup_intersection_codim_subadd n V1 (kerSkew1D n M MT) hV1 hK
  have hN_pos : (0 : Int) < ((5 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hmul := Int.mul_le_mul hc1 hrk (Int.le_of_lt hN_pos) (Int.le_trans (Int.le_of_lt hN_pos) hc1)
  have hpow : ((5 ^ (c1 + rk) : Nat) : Int) = ((5 ^ c1 : Nat) : Int) * ((5 ^ rk : Nat) : Int) := by
    rw [Nat.pow_add]
    push_cast
    rfl
  have hcomb : ((5 ^ n : Nat) : Int) * ((5 ^ n : Nat) : Int) <=
               ((5 ^ n : Nat) : Int) * (((5 ^ (c1 + rk) : Nat) : Int) * card1D n V_sym) := by
    have hfac_nn : (0 : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) := Int.natCast_nonneg (5 ^ (c1 + rk))
    have h2 := Int.mul_le_mul_of_nonneg_left hinter hfac_nn
    rw [hpow] at h2 ⊢
    grind
  by_cases hle : ((5 ^ n : Nat) : Int) <= ((5 ^ (c1 + rk) : Nat) : Int) * card1D n V_sym
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : ((5 ^ (c1 + rk) : Nat) : Int) * card1D n V_sym < ((5 ^ n : Nat) : Int)) hN_pos
    omega

/-! ### Part 3: Supplementary Non-Vacuity and Sharpness Witnesses -/

/-- All-dimension non-vacuity of `m03_symmetric_subspace_codim_budget`: for every `n : Nat`,
    the full subgroup `V1 = F_5^n` (`c1 = 0`) and the symmetric identity pair `M = MT = id`
    (`rk = 0`) jointly satisfy all hypotheses with tight equality `card1D n V_sym = 5^n`. -/
theorem nonvacuity_m03_symmetric_subspace_codim_budget_all_n (n : Nat) :
    ∃ (c1 rk : Nat) (V1 : Nat → Bool) (M MT : Nat → Nat),
      IsSubgroup1D n V1 ∧
      (∀ x, x < 5 ^ n → M x < 5 ^ n) ∧
      (∀ x, x < 5 ^ n → MT x < 5 ^ n) ∧
      (∀ x y, x < 5 ^ n → y < 5 ^ n → M (f5Add n x y) = f5Add n (M x) (M y)) ∧
      (∀ x y, x < 5 ^ n → y < 5 ^ n → MT (f5Add n x y) = f5Add n (MT x) (MT y)) ∧
      ((5 ^ n : Nat) : Int) <= ((5 ^ c1 : Nat) : Int) * card1D n V1 ∧
      ((5 ^ n : Nat) : Int) <= ((5 ^ rk : Nat) : Int) * card1D n (kerSkew1D n M MT) ∧
      card1D n (inter1D V1 (kerSkew1D n M MT)) = ((5 ^ n : Nat) : Int) := by
  refine ⟨0, 0, fun _ => true, fun x => x, fun x => x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro x hx; exact hx
  · intro x hx; exact hx
  · intro _ _ _ _; rfl
  · intro _ _ _ _; rfl
  · unfold card1D
    simp only [ite_true]
    rw [intFinSum_const]
    simp
  · have hker : ∀ x, x < 5 ^ n → kerSkew1D n (fun u => u) (fun u => u) x = true := by
      intro x _
      unfold kerSkew1D f5Sub
      rw [decide_eq_true_eq]
      exact f5Add_neg_self n x
    unfold card1D
    rw [intFinSum_congr (5 ^ n) (fun x hx => by rw [hker x hx]), intFinSum_const]
    simp
  · have hsym : ∀ x, x < 5 ^ n → inter1D (fun _ => true) (kerSkew1D n (fun u => u) (fun u => u)) x = true := by
      intro x _
      unfold inter1D kerSkew1D f5Sub
      simp only [Bool.true_and, decide_eq_true_eq]
      exact f5Add_neg_self n x
    unfold card1D
    rw [intFinSum_congr (5 ^ n) (fun x hx => by rw [hsym x hx]), intFinSum_const]
    simp

/-- Concrete non-trivial non-vacuity and sharpness witness on `F_5^3`:
    `V1 = {(x0, x1, 0)}` (proper subgroup, `c1 = 1`, `|V1| = 25`),
    `M(x0, x1, x2) = (x1, 0, 0)`, and `MT(x0, x1, x2) = (0, x0, 0)` form a genuine
    non-symmetric (`M 1 ≠ MT 1`) `f5Dot`-adjoint pair (`∀ x y, f5Dot 3 (M x) y = f5Dot 3 x (MT y)`)
    whose skew kernel `ker(M - MT) = {(0, 0, x2)}` has codimension `rk = 2` (`|ker| = 5`),
    yielding tight equality in both `m03_subgroup_intersection_codim_subadd` (`25 * 5 = 125 * 1`)
    and `m03_symmetric_subspace_codim_budget` (`125 = 5^(1 + 2) * 1`). -/
theorem nonvacuity_m03_symmetric_subspace_codim_budget_f5_3_sharp :
    let V1 : Nat → Bool := fun x => decide ((x / 25) % 5 = 0)
    let M : Nat → Nat := fun x => (x / 5) % 5
    let MT : Nat → Nat := fun x => 5 * (x % 5)
    IsSubgroup1D 3 V1 ∧
    (∀ x, x < 5 ^ 3 → M x < 5 ^ 3) ∧
    (∀ x, x < 5 ^ 3 → MT x < 5 ^ 3) ∧
    (∀ x y, x < 5 ^ 3 → y < 5 ^ 3 → M (f5Add 3 x y) = f5Add 3 (M x) (M y)) ∧
    (∀ x y, x < 5 ^ 3 → y < 5 ^ 3 → MT (f5Add 3 x y) = f5Add 3 (MT x) (MT y)) ∧
    (∀ x y, f5Dot 3 (M x) y = f5Dot 3 x (MT y)) ∧
    M 1 ≠ MT 1 ∧
    card1D 3 V1 = 25 ∧
    card1D 3 (kerSkew1D 3 M MT) = 5 ∧
    card1D 3 (inter1D V1 (kerSkew1D 3 M MT)) = 1 ∧
    ((5 ^ 3 : Nat) : Int) = ((5 ^ 1 : Nat) : Int) * card1D 3 V1 ∧
    ((5 ^ 3 : Nat) : Int) = ((5 ^ 2 : Nat) : Int) * card1D 3 (kerSkew1D 3 M MT) ∧
    ((5 ^ 3 : Nat) : Int) = ((5 ^ (1 + 2) : Nat) : Int) * card1D 3 (inter1D V1 (kerSkew1D 3 M MT)) := by
  intro V1 M MT
  have hf5Add3 : ∀ x y, f5Add 3 x y =
      (x % 5 + y % 5) % 5 + 5 * ((x / 5 % 5 + y / 5 % 5) % 5 + 5 * ((x / 25 % 5 + y / 25 % 5) % 5)) := by
    intro x y
    simp only [f5Add, Nat.mul_zero, Nat.add_zero]
    have h25 : ∀ z : Nat, z / 5 / 5 = z / 25 := fun z => by omega
    rw [h25 x, h25 y]
  have hf5Neg3 : ∀ x, f5Neg 3 x =
      (5 - x % 5) % 5 + 5 * ((5 - x / 5 % 5) % 5 + 5 * ((5 - x / 25 % 5) % 5)) := by
    intro x
    simp only [f5Neg, Nat.mul_zero, Nat.add_zero]
    have h25 : ∀ z : Nat, z / 5 / 5 = z / 25 := fun z => by omega
    rw [h25 x]
  have hd0 : ∀ a b c : Nat, a < 5 → b < 5 → c < 5 →
      (a + 5 * (b + 5 * c)) % 5 = a := fun a b c ha hb hc => by omega
  have hd1 : ∀ a b c : Nat, a < 5 → b < 5 → c < 5 →
      ((a + 5 * (b + 5 * c)) / 5) % 5 = b := fun a b c ha hb hc => by omega
  have hd2 : ∀ a b c : Nat, a < 5 → b < 5 → c < 5 →
      ((a + 5 * (b + 5 * c)) / 25) % 5 = c := fun a b c ha hb hc => by omega
  have hV1 : IsSubgroup1D 3 V1 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro x y _ _ hx hy
      dsimp only [V1] at hx hy ⊢
      rw [decide_eq_true_eq] at hx hy ⊢
      rw [hf5Add3 x y,
          hd2 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
          hx, hy]
    · intro x _ hx
      dsimp only [V1] at hx ⊢
      rw [decide_eq_true_eq] at hx ⊢
      rw [hf5Neg3 x,
          hd2 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
          hx]
  have hM_lt : ∀ x, x < 5 ^ 3 → M x < 5 ^ 3 := fun x _ => by dsimp only [M]; omega
  have hMT_lt : ∀ x, x < 5 ^ 3 → MT x < 5 ^ 3 := fun x _ => by dsimp only [MT]; omega
  have hM_add : ∀ x y, x < 5 ^ 3 → y < 5 ^ 3 → M (f5Add 3 x y) = f5Add 3 (M x) (M y) := by
    intro x y _ _
    dsimp only [M]
    rw [hf5Add3 x y, hf5Add3 (x / 5 % 5) (y / 5 % 5),
        hd1 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    have h1 : x / 5 % 5 % 5 = x / 5 % 5 := Nat.mod_mod _ 5
    have h2 : y / 5 % 5 % 5 = y / 5 % 5 := Nat.mod_mod _ 5
    have h3 : x / 5 % 5 / 5 = 0 := by omega
    have h4 : y / 5 % 5 / 5 = 0 := by omega
    have h5 : x / 5 % 5 / 25 = 0 := by omega
    have h6 : y / 5 % 5 / 25 = 0 := by omega
    rw [h1, h2, h3, h4, h5, h6]
    simp
  have hMT_add : ∀ x y, x < 5 ^ 3 → y < 5 ^ 3 → MT (f5Add 3 x y) = f5Add 3 (MT x) (MT y) := by
    intro x y _ _
    dsimp only [MT]
    rw [hf5Add3 x y, hf5Add3 (5 * (x % 5)) (5 * (y % 5)),
        hd0 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    have h1 : 5 * (x % 5) % 5 = 0 := by omega
    have h2 : 5 * (y % 5) % 5 = 0 := by omega
    have h3 : 5 * (x % 5) / 5 = x % 5 := by omega
    have h4 : 5 * (y % 5) / 5 = y % 5 := by omega
    have h5 : 5 * (x % 5) / 25 = 0 := by omega
    have h6 : 5 * (y % 5) / 25 = 0 := by omega
    rw [h1, h2, h3, h4, h5, h6, Nat.mod_mod, Nat.mod_mod]
    simp
  have hadj : ∀ x y, f5Dot 3 (M x) y = f5Dot 3 x (MT y) := by
    intro x y
    dsimp only [M, MT]
    simp only [f5Dot]
    have hM0 : (x / 5) % 5 % 5 = (x / 5) % 5 := Nat.mod_mod _ 5
    have hM1 : (x / 5) % 5 / 5 = 0 := by omega
    have hMT0 : 5 * (y % 5) % 5 = 0 := by omega
    have hMT1 : 5 * (y % 5) / 5 = y % 5 := by omega
    have hMT2 : y % 5 / 5 = 0 := by omega
    rw [hM0, hM1, hMT0, hMT1, hMT2]
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
               Nat.mod_mod]
  have hneq : M 1 ≠ MT 1 := by decide
  have hker_iff : ∀ x, x < 5 ^ 3 → (kerSkew1D 3 M MT x = true ↔ x % 5 = 0 ∧ (x / 5) % 5 = 0) := by
    intro x _
    unfold kerSkew1D f5Sub
    dsimp only [M, MT]
    rw [decide_eq_true_eq, hf5Neg3 (5 * (x % 5)), hf5Add3 ((x / 5) % 5)]
    have ha0 : 5 * (x % 5) % 5 = 0 := by omega
    have ha1 : 5 * (x % 5) / 5 % 5 = x % 5 := by omega
    have ha2 : 5 * (x % 5) / 25 % 5 = 0 := by omega
    rw [ha0, ha1, ha2]
    have hneg_simp : (5 - 0) % 5 + 5 * ((5 - x % 5) % 5 + 5 * ((5 - 0) % 5)) =
        0 + 5 * (((5 - x % 5) % 5) + 5 * 0) := by omega
    rw [hneg_simp]
    have hn0 : (0 + 5 * ((5 - x % 5) % 5 + 5 * 0)) % 5 = 0 := by omega
    have hn1 : (0 + 5 * ((5 - x % 5) % 5 + 5 * 0)) / 5 % 5 = (5 - x % 5) % 5 := by omega
    have hn2 : (0 + 5 * ((5 - x % 5) % 5 + 5 * 0)) / 25 % 5 = 0 := by omega
    have hm0 : (x / 5) % 5 % 5 = (x / 5) % 5 := Nat.mod_mod _ 5
    have hm1 : (x / 5) % 5 / 5 % 5 = 0 := by omega
    have hm2 : (x / 5) % 5 / 25 % 5 = 0 := by omega
    rw [hn0, hn1, hn2, hm0, hm1, hm2]
    omega
  have hcV1 : card1D 3 V1 = 25 := by
    unfold card1D
    show intFinSum (fun x => if V1 x then (1 : Int) else 0) (5 * 25) = 25
    rw [intFinSum_base5_split]
    have houter : ∀ r0, r0 < 5 →
        intFinSum (fun q => if V1 (r0 + 5 * q) then (1 : Int) else 0) 25 = 5 := by
      intro r0 hr0
      show intFinSum (fun q => if V1 (r0 + 5 * q) then (1 : Int) else 0) (5 * 5) = 5
      rw [intFinSum_base5_split]
      have hmid : ∀ r1, r1 < 5 →
          intFinSum (fun r2 => if V1 (r0 + 5 * (r1 + 5 * r2)) then (1 : Int) else 0) 5 = 1 := by
        intro r1 hr1
        have hcongr : ∀ r2, r2 < 5 →
            (if V1 (r0 + 5 * (r1 + 5 * r2)) then (1 : Int) else 0) =
            (if r2 = 0 then (1 : Int) else 0) := by
          intro r2 hr2
          have hd : (r0 + 5 * (r1 + 5 * r2)) / 25 % 5 = r2 := hd2 r0 r1 r2 hr0 hr1 hr2
          simp only [V1, hd]
          by_cases h0 : r2 = 0 <;> simp [h0]
        rw [intFinSum_congr 5 hcongr]
        exact intFinSum_indicator (fun _ => (1 : Int)) 0 5 (by omega)
      rw [intFinSum_congr 5 hmid, intFinSum_const]
      rfl
    rw [intFinSum_congr 5 houter, intFinSum_const]
    rfl
  have hcK : card1D 3 (kerSkew1D 3 M MT) = 5 := by
    unfold card1D
    show intFinSum (fun x => if kerSkew1D 3 M MT x then (1 : Int) else 0) (5 * 25) = 5
    rw [intFinSum_base5_split]
    have houter : ∀ r0, r0 < 5 →
        intFinSum (fun q => if kerSkew1D 3 M MT (r0 + 5 * q) then (1 : Int) else 0) 25 =
        (if r0 = 0 then (5 : Int) else 0) := by
      intro r0 hr0
      show intFinSum (fun q => if kerSkew1D 3 M MT (r0 + 5 * q) then (1 : Int) else 0) (5 * 5) =
        (if r0 = 0 then (5 : Int) else 0)
      rw [intFinSum_base5_split]
      have hmid : ∀ r1, r1 < 5 →
          intFinSum (fun r2 => if kerSkew1D 3 M MT (r0 + 5 * (r1 + 5 * r2)) then (1 : Int) else 0) 5 =
          (if r1 = 0 then (if r0 = 0 then (5 : Int) else 0) else 0) := by
        intro r1 hr1
        have hcongr : ∀ r2, r2 < 5 →
            (if kerSkew1D 3 M MT (r0 + 5 * (r1 + 5 * r2)) then (1 : Int) else 0) =
            (if r0 = 0 ∧ r1 = 0 then (1 : Int) else 0) := by
          intro r2 hr2
          have hlt : r0 + 5 * (r1 + 5 * r2) < 5 ^ 3 := by omega
          have hiff := hker_iff (r0 + 5 * (r1 + 5 * r2)) hlt
          rw [hd0 r0 r1 r2 hr0 hr1 hr2, hd1 r0 r1 r2 hr0 hr1 hr2] at hiff
          by_cases h01 : r0 = 0 ∧ r1 = 0
          · have hk : kerSkew1D 3 M MT (r0 + 5 * (r1 + 5 * r2)) = true := hiff.mpr h01
            rw [hk]
            simp only [ite_true, h01.1, h01.2, and_self]
          · have hk : kerSkew1D 3 M MT (r0 + 5 * (r1 + 5 * r2)) = false := by
              cases hval : kerSkew1D 3 M MT (r0 + 5 * (r1 + 5 * r2))
              · rfl
              · exact absurd (hiff.mp hval) h01
            rw [hk]
            simp [h01]
        rw [intFinSum_congr 5 hcongr, intFinSum_const]
        by_cases h1 : r1 = 0 <;> by_cases h0 : r0 = 0 <;> simp [h1, h0]
      rw [intFinSum_congr 5 hmid]
      exact intFinSum_indicator (fun _ => if r0 = 0 then (5 : Int) else 0) 0 5 (by omega)
    rw [intFinSum_congr 5 houter]
    exact intFinSum_indicator (fun _ => (5 : Int)) 0 5 (by omega)
  have hcS : card1D 3 (inter1D V1 (kerSkew1D 3 M MT)) = 1 := by
    unfold card1D
    have hcongr : ∀ x, x < 5 ^ 3 →
        (if inter1D V1 (kerSkew1D 3 M MT) x then (1 : Int) else 0) =
        (if x = 0 then (1 : Int) else 0) := by
      intro x hx
      unfold inter1D
      by_cases h0 : x = 0
      · subst h0
        have hV0 : V1 0 = true := by decide
        have hK0 : kerSkew1D 3 M MT 0 = true := (hker_iff 0 hx).mpr ⟨by omega, by omega⟩
        simp [hV0, hK0]
      · have hf : (V1 x && kerSkew1D 3 M MT x) = false := by
          cases hval : (V1 x && kerSkew1D 3 M MT x)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true] at hval
            have h2 : (x / 25) % 5 = 0 := by
              dsimp only [V1] at hval
              exact decide_eq_true_eq.mp hval.1
            have h01 := (hker_iff x hx).mp hval.2
            omega
        simp [hf, h0]
    rw [intFinSum_congr (5 ^ 3) hcongr]
    exact intFinSum_indicator (fun _ => (1 : Int)) 0 (5 ^ 3) (by omega)
  refine ⟨hV1, hM_lt, hMT_lt, hM_add, hMT_add, hadj, hneq, hcV1, hcK, hcS, ?_, ?_, ?_⟩
  · rw [hcV1]; rfl
  · rw [hcK]; rfl
  · rw [hcS]; rfl

end Erdos142.M03_2DSymplecticQuadLift
