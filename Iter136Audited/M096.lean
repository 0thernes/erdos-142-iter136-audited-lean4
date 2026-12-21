set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M096 — Non-Convex Cartesian-Product 3-AP-Free Lift, Chromatic Lower Bound, and Asymptotic Crossover

- **Original atlas filename:** `S5_NonConvex_GridChromatic_ProductCore.lean`
- **Namespace:** `Erdos142.S5NonConvexGridChromatic`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic and rewrite errors (base-case rewrite in
`natFinSum_swap`, semicolon-scoped subgoals in `natFinSum_indicator` /
`natFinSum_base_split` / `nonconvex_product_grid_3ap_free`, looping `simp` in the
`m = 0` branch of `natFinSum_base_split`, unguided `Nat.mul_comm` matching `2 * M`
instead of `b ^ q * b`, nonlinear `omega` goals with `b * (x / b)`, and unreduced
`r + 1 + 1 - 1` inside `asymptotic_crossover_triBehrend_beats_product`). No
mathematical defects were found in any of the 12 original theorem statements. All
12 original theorems (8 `natFinSum` helpers and 4 main theorems) are proved
verbatim without weakening in standalone zero-import Lean 4.36.0 Core, accompanied
by 5 supplementary theorems (`inProdBox_card`, `subset_3ap_chromatic_lower_bound`,
`box_3ap_chromatic_lower_bound`, `nonvacuity_grid_3ap_chromatic_lower_bound`, and
`asymptotic_crossover_explicit_threshold`).

**Exact formal boundary:** This module machine-checks:
1. The base-`(2 * M + 1)` Cartesian-product lift (`nonconvex_product_grid_3ap_free`):
   for every `M, d : Nat` and 3-AP-free `S ⊆ {0 .. M}`, the base-`(2 * M + 1)` digit
   box `inProdBox (2 * M + 1) M S d` is 3-AP-free on `{0 .. (2 * M + 1)^d - 1}` of
   exact cardinality `(cardInt (M + 1) S)^d`.
2. The concrete `{0, 1, 3, 4}^3` witness (`nonconvex_beats_triBehrend_on_4_cube`):
   `inProdBox 9 4 set4of5 3` is 3-AP-free on `{0 .. 9^3 - 1}` of exact size `64`
   (comparing `64` against the size-`24` triangular Behrend shell on `{0..4}^3` is
   external to this file).
3. The pigeonhole chromatic lower bound `N ≤ C * R` on `{0 .. N - 1}`
   (`grid_3ap_chromatic_lower_bound`), its non-vacuity on `(N, C, R) = (5, 2, 4)`
   (`nonvacuity_grid_3ap_chromatic_lower_bound`), and the subset and base-`(2 * M + 1)`
   box restrictions (`subset_3ap_chromatic_lower_bound`, `box_3ap_chromatic_lower_bound`,
   yielding `(M + 1)^d ≤ C * R`).
4. The exact integer exponential-vs-linear crossover inequality
   `(d * K1 + 1) * s^d < (M + 1)^d` for all `1 ≤ s < M + 1`, all `K1 : Nat`, and all
   `d ≥ 2 * s * s * (K1 + 1) + 2` (`asymptotic_crossover_explicit_threshold` and
   `asymptotic_crossover_triBehrend_beats_product`). The pigeonhole shell construction
   producing a triangular Behrend shell of size `≥ (M + 1)^d / (d * K1 + 1)` is
   formalized separately and is not restated in this module.
-/

namespace Erdos142.S5NonConvexGridChromatic

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_zero : ∀ k, natFinSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [natFinSum, natFinSum_zero k]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]

theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i ≤ g i) → natFinSum f k ≤ natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k,
        natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → natFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [natFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : natFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc natFinSum (fun i => if i = M then g i else 0) M
            = natFinSum (fun _ => 0) M := natFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := natFinSum_zero M
      simp [hz]
    · simp [heq, natFinSum_indicator g x0 M (by omega)]

theorem natFinSum_base_split (b : Nat) (hb : 0 < b) (f : Nat → Nat) :
    ∀ m, natFinSum f (b * m) = natFinSum (fun r => natFinSum (fun q => f (r + b * q)) m) b
  | 0 => by
    simp only [Nat.mul_zero, natFinSum]
    rw [natFinSum_zero]
  | m + 1 => by
    have hsplit : ∀ k, natFinSum f (b * m + k) =
        natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ r ihr =>
        have he : b * m + (r + 1) = (b * m + r) + 1 := by omega
        rw [he]
        simp only [natFinSum]
        rw [ihr, Nat.add_comm r (b * m)]
        omega
    rw [Nat.mul_succ, hsplit b, natFinSum_base_split b hb f m]
    rw [← natFinSum_add (fun r => natFinSum (fun q => f (r + b * q)) m) (fun r => f (r + b * m)) b]
    apply natFinSum_congr b
    intro r _
    simp [natFinSum]

private theorem div_mod_unique_linear {b q1 r1 q2 r2 : Nat}
    (hr1 : r1 < b) (hr2 : r2 < b) (heq : b * q1 + r1 = b * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    by_cases hlt : q1 < q2
    · have h1 : b * (q1 + 1) ≤ b * q2 := Nat.mul_le_mul_left b hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · by_cases hgt : q2 < q1
      · have h1 : b * (q2 + 1) ≤ b * q1 := Nat.mul_le_mul_left b hgt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      · omega
  subst hq
  exact ⟨rfl, by omega⟩

def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true → x + z = 2 * y → x = y

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

def inProdBox (b M : Nat) (S : Nat → Bool) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % b ≤ M) && S (x % b) && inProdBox b M S d (x / b)

/-- Exact base-`(2 * M + 1)` product-box cardinality, unconditionally for any digit indicator `S`. -/
theorem inProdBox_card (M : Nat) (S : Nat → Bool) :
    ∀ d, cardInt ((2 * M + 1) ^ d) (inProdBox (2 * M + 1) M S d) = (cardInt (M + 1) S) ^ d := by
  let b := 2 * M + 1
  have hb : 0 < b := by omega
  intro d
  induction d with
  | zero =>
    simp [cardInt, inProdBox, natFinSum]
  | succ q ih =>
    unfold cardInt
    change natFinSum (fun x => if inProdBox b M S (q + 1) x = true then 1 else 0) (b ^ (q + 1)) =
      (natFinSum (fun x => if S x = true then 1 else 0) (M + 1)) ^ (q + 1)
    rw [Nat.pow_succ b q, Nat.mul_comm (b ^ q) b, natFinSum_base_split b hb]
    have h1 : ∀ r, r < b →
        natFinSum (fun t => if inProdBox b M S (q + 1) (r + b * t) = true then 1 else 0) (b ^ q) =
        if (decide (r ≤ M) && S r) = true then cardInt (M + 1) S ^ q else 0 := by
      intro r hr
      have hc : ∀ t, t < b ^ q →
          (if inProdBox b M S (q + 1) (r + b * t) = true then 1 else 0) =
          if (decide (r ≤ M) && S r) = true then
            (if inProdBox b M S q t = true then 1 else 0)
          else 0 := by
        intro t _
        simp only [inProdBox, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
        by_cases hle : r ≤ M <;> cases hSr : S r <;> simp [hle]
      rw [natFinSum_congr (b ^ q) hc]
      by_cases hcnd : (decide (r ≤ M) && S r) = true
      · simp only [hcnd, ite_true]
        exact ih
      · simp only [hcnd]
        exact natFinSum_zero (b ^ q)
    rw [natFinSum_congr b h1]
    have hsplit : ∀ k, M + 1 ≤ k →
        natFinSum (fun r => if (decide (r ≤ M) && S r) = true then cardInt (M + 1) S ^ q else 0) k =
        natFinSum (fun r => if S r = true then cardInt (M + 1) S ^ q else 0) (M + 1) := by
      intro k
      induction k with
      | zero =>
        intro h
        omega
      | succ t iht =>
        intro ht
        by_cases he : t = M
        · rw [he]
          apply natFinSum_congr (M + 1)
          intro r hr
          have hle : r ≤ M := by omega
          simp [hle]
        · simp only [natFinSum]
          have hgt : ¬(t ≤ M) := by omega
          simp only [hgt, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
          exact iht (by omega)
    rw [hsplit b (by omega)]
    have hmul_r : ∀ (g : Nat → Bool) n c,
        natFinSum (fun r => if g r = true then c else 0) n =
        natFinSum (fun r => if g r = true then 1 else 0) n * c := by
      intro g n c
      induction n with
      | zero => simp [natFinSum]
      | succ t iht =>
        simp only [natFinSum, iht]
        cases g t <;> simp [Nat.add_mul, Nat.one_mul]
    rw [hmul_r S (M + 1) (cardInt (M + 1) S ^ q)]
    change cardInt (M + 1) S * cardInt (M + 1) S ^ q = cardInt (M + 1) S ^ (q + 1)
    rw [Nat.pow_succ, Nat.mul_comm]

/-- **THEOREM 1 (NON-CONVEX CARTESIAN-PRODUCT 3-AP-FREE LIFT IN BASE `2*M + 1`)**:
    If `S ⊆ {0 .. M}` is 3-AP-free, then `inProdBox (2*M+1) M S d` is 3-AP-free on `{0 .. (2*M+1)^d - 1}`
    of exact cardinality `(cardInt (M + 1) S)^d`. -/
theorem nonconvex_product_grid_3ap_free (M : Nat) (S : Nat → Bool) (hS : Is3APFreeInt (M + 1) S) :
    ∀ d, Is3APFreeInt ((2 * M + 1) ^ d) (inProdBox (2 * M + 1) M S d) ∧
         cardInt ((2 * M + 1) ^ d) (inProdBox (2 * M + 1) M S d) = (cardInt (M + 1) S) ^ d := by
  let b := 2 * M + 1
  have hb : 0 < b := by omega
  intro d
  refine ⟨?_, inProdBox_card M S d⟩
  induction d with
  | zero =>
    intro x y z hx hy _ _ _ _ _
    simp at hx hy
    omega
  | succ q ih =>
    intro x y z hx hy hz hPx hPy hPz hap
    unfold inProdBox at hPx hPy hPz
    have ⟨h1x, htx⟩ := (Bool.and_eq_true _ _).mp hPx
    have ⟨hxM0, hSx⟩ := (Bool.and_eq_true _ _).mp h1x
    have ⟨h1y, hty⟩ := (Bool.and_eq_true _ _).mp hPy
    have ⟨hyM0, hSy⟩ := (Bool.and_eq_true _ _).mp h1y
    have ⟨h1z, htz⟩ := (Bool.and_eq_true _ _).mp hPz
    have ⟨hzM0, hSz⟩ := (Bool.and_eq_true _ _).mp h1z
    have hxM : x % b ≤ M := of_decide_eq_true hxM0
    have hyM : y % b ≤ M := of_decide_eq_true hyM0
    have hzM : z % b ≤ M := of_decide_eq_true hzM0
    have dx := Nat.div_add_mod x b
    have dy := Nat.div_add_mod y b
    have dz := Nat.div_add_mod z b
    have heq_lin : b * (x / b + z / b) + (x % b + z % b) = b * (2 * (y / b)) + 2 * (y % b) := by
      have hL : b * (x / b + z / b) = b * (x / b) + b * (z / b) := Nat.mul_add b (x / b) (z / b)
      have hR : b * (2 * (y / b)) = 2 * (b * (y / b)) := Nat.mul_left_comm b 2 (y / b)
      omega
    have ⟨hdiv, hmod⟩ := div_mod_unique_linear (by omega : x % b + z % b < b)
      (by omega : 2 * (y % b) < b) heq_lin
    have em : x % b = y % b :=
      hS (x % b) (y % b) (z % b) (by omega) (by omega) (by omega) hSx hSy hSz hmod
    rw [Nat.pow_succ] at hx hy hz
    have ed : x / b = y / b :=
      ih (x / b) (y / b) (z / b)
        ((Nat.div_lt_iff_lt_mul hb).mpr hx)
        ((Nat.div_lt_iff_lt_mul hb).mpr hy)
        ((Nat.div_lt_iff_lt_mul hb).mpr hz)
        htx hty htz hdiv
    rw [← dx, ← dy, em, ed]

def set4of5 (a : Nat) : Bool := a == 0 || a == 1 || a == 3 || a == 4

/-- **THEOREM 2 (CONCRETE 3-AP-FREE PRODUCT WITNESS ON `{0..4}^3` IN BASE 9: CARDINALITY 64)**:
    `inProdBox 9 4 set4of5 3` is 3-AP-free on `{0 .. 9^3 - 1}` of exact cardinality `64`. -/
theorem nonconvex_beats_triBehrend_on_4_cube :
    Is3APFreeInt (9 ^ 3) (inProdBox 9 4 set4of5 3) ∧
    cardInt (9 ^ 3) (inProdBox 9 4 set4of5 3) = 64 := by
  have hS_fin : ∀ x y z : Fin 5, set4of5 x.val = true → set4of5 y.val = true → set4of5 z.val = true →
      x.val + z.val = 2 * y.val → x.val = y.val := by decide
  have hS_free : Is3APFreeInt 5 set4of5 :=
    fun x y z hx hy hz h1 h2 h3 hap => hS_fin ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 h3 hap
  have hS_card : cardInt 5 set4of5 = 4 := by decide
  have ⟨hfree, hcard⟩ := nonconvex_product_grid_3ap_free 4 set4of5 hS_free 3
  rw [hS_card] at hcard
  exact ⟨hfree, hcard⟩

/-- **THEOREM 3 (UNIVERSAL CHROMATIC LOWER BOUND ON `{0 .. N - 1}`)**:
    For any `C`-coloring `col : {0 .. N - 1} → {0 .. C - 1}` whose color classes are 3-AP-free on
    `{0 .. N - 1}`, if every 3-AP-free subset of `{0 .. N - 1}` has cardinality `≤ R`, then
    `N ≤ C * R`. -/
theorem grid_3ap_chromatic_lower_bound (N C R : Nat) (col : Nat → Nat)
    (hvalid : ∀ x, x < N → col x < C)
    (hfree : ∀ c, c < C → Is3APFreeInt N (fun x => decide (col x = c)))
    (hub : ∀ A : Nat → Bool, Is3APFreeInt N A → cardInt N A ≤ R) :
    N ≤ C * R := by
  have hsum_eq : natFinSum (fun c => cardInt N (fun x => decide (col x = c))) C = N := by
    unfold cardInt
    rw [natFinSum_swap]
    have hx : ∀ x, x < N → natFinSum (fun c => if decide (col x = c) = true then 1 else 0) C = 1 := by
      intro x hx
      have hc : ∀ c, c < C →
          (if decide (col x = c) = true then 1 else 0) = if c = col x then 1 else 0 := by
        intro c _
        by_cases he : c = col x <;> simp [he, eq_comm]
      rw [natFinSum_congr C hc, natFinSum_indicator (fun _ => 1) (col x) C (hvalid x hx)]
    rw [natFinSum_congr N hx, natFinSum_const, Nat.mul_one]
  have hle := natFinSum_mono C (fun c hc => hub _ (hfree c hc))
  rw [natFinSum_const, hsum_eq] at hle
  exact hle

/-- Subset-restricted chromatic lower bound: for any subset `B` of `{0 .. N - 1}` and any
    `C`-coloring of `B` into 3-AP-free color classes, if every 3-AP-free subset of `B` has
    cardinality `≤ R`, then `cardInt N B ≤ C * R`. -/
theorem subset_3ap_chromatic_lower_bound (N C R : Nat) (B : Nat → Bool) (col : Nat → Nat)
    (hvalid : ∀ x, x < N → B x = true → col x < C)
    (hfree : ∀ c, c < C → Is3APFreeInt N (fun x => B x && decide (col x = c)))
    (hub : ∀ A : Nat → Bool,
      (∀ x, x < N → A x = true → B x = true) → Is3APFreeInt N A → cardInt N A ≤ R) :
    cardInt N B ≤ C * R := by
  have hsum_eq :
      natFinSum (fun c => cardInt N (fun x => B x && decide (col x = c))) C = cardInt N B := by
    unfold cardInt
    rw [natFinSum_swap]
    have hx : ∀ x, x < N →
        natFinSum (fun c => if (B x && decide (col x = c)) = true then 1 else 0) C =
        if B x = true then 1 else 0 := by
      intro x hx
      cases hBx : B x
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        exact natFinSum_zero C
      · simp only [Bool.true_and, ite_true]
        have hc : ∀ c, c < C →
            (if decide (col x = c) = true then 1 else 0) = if c = col x then 1 else 0 := by
          intro c _
          by_cases he : c = col x <;> simp [he, eq_comm]
        rw [natFinSum_congr C hc, natFinSum_indicator (fun _ => 1) (col x) C (hvalid x hx hBx)]
    exact natFinSum_congr N hx
  have hle := natFinSum_mono C (fun c hc =>
    hub (fun x => B x && decide (col x = c))
      (fun x _ h => ((Bool.and_eq_true _ _).mp h).1)
      (hfree c hc))
  rw [natFinSum_const, hsum_eq] at hle
  exact hle

/-- Box-restricted chromatic lower bound on `{0 .. M}^d` embedded in base `2 * M + 1`:
    `(M + 1)^d ≤ C * R` whenever every 3-AP-free subset of `{0 .. M}^d` has size `≤ R`. -/
theorem box_3ap_chromatic_lower_bound (M d C R : Nat) (col : Nat → Nat)
    (hvalid : ∀ x, x < (2 * M + 1) ^ d →
      inProdBox (2 * M + 1) M (fun _ => true) d x = true → col x < C)
    (hfree : ∀ c, c < C →
      Is3APFreeInt ((2 * M + 1) ^ d)
        (fun x => inProdBox (2 * M + 1) M (fun _ => true) d x && decide (col x = c)))
    (hub : ∀ A : Nat → Bool,
      (∀ x, x < (2 * M + 1) ^ d → A x = true →
        inProdBox (2 * M + 1) M (fun _ => true) d x = true) →
      Is3APFreeInt ((2 * M + 1) ^ d) A → cardInt ((2 * M + 1) ^ d) A ≤ R) :
    (M + 1) ^ d ≤ C * R := by
  have hcard : cardInt ((2 * M + 1) ^ d) (inProdBox (2 * M + 1) M (fun _ => true) d) = (M + 1) ^ d := by
    rw [inProdBox_card M (fun _ => true) d]
    have h1 : cardInt (M + 1) (fun _ => true) = M + 1 := by
      unfold cardInt
      simp only [ite_true]
      rw [natFinSum_const, Nat.mul_one]
    rw [h1]
  rw [← hcard]
  exact subset_3ap_chromatic_lower_bound ((2 * M + 1) ^ d) C R
    (inProdBox (2 * M + 1) M (fun _ => true) d) col hvalid hfree hub

/-- Non-vacuity witness for `grid_3ap_chromatic_lower_bound`: on `{0..4}` (`N = 5`),
    the 2-coloring `{0, 1, 3, 4} ⊔ {2}` has 3-AP-free color classes and every 3-AP-free subset
    of `{0..4}` has cardinality `≤ 4` (since `(0, 1, 2)` is a 3-AP), witnessing `5 ≤ 2 * 4`. -/
theorem nonvacuity_grid_3ap_chromatic_lower_bound :
    ∃ (N C R : Nat) (col : Nat → Nat),
      (∀ x, x < N → col x < C) ∧
      (∀ c, c < C → Is3APFreeInt N (fun x => decide (col x = c))) ∧
      (∀ A : Nat → Bool, Is3APFreeInt N A → cardInt N A ≤ R) ∧
      N ≤ C * R := by
  let col : Nat → Nat := fun x => if set4of5 x then 0 else 1
  refine ⟨5, 2, 4, col, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp only [col]
    cases set4of5 x <;> simp
  · intro c hc
    have hfree_fin : ∀ x y z : Fin 5,
        decide (col x.val = c) = true → decide (col y.val = c) = true →
        decide (col z.val = c) = true → x.val + z.val = 2 * y.val → x.val = y.val := by
      have hc01 : c = 0 ∨ c = 1 := by omega
      cases hc01 with
      | inl h0 => subst h0; decide
      | inr h1 => subst h1; decide
    exact fun x y z hx hy hz h1 h2 h3 hap => hfree_fin ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 h3 hap
  · intro A hA
    have hnot012 : ¬(A 0 = true ∧ A 1 = true ∧ A 2 = true) := by
      intro ⟨h0, h1, h2⟩
      have heq := hA 0 1 2 (by omega) (by omega) (by omega) h0 h1 h2 (by omega)
      omega
    unfold cardInt
    simp only [natFinSum]
    cases h0 : A 0 <;> cases h1 : A 1 <;> cases h2 : A 2 <;>
      cases h3 : A 3 <;> cases h4 : A 4 <;> simp_all
  · omega

/-- Explicit-threshold form of Theorem 4: for all `1 ≤ s < M + 1`, all `K1 : Nat`, and all
    `d ≥ 2 * s * s * (K1 + 1) + 2`, `(d * K1 + 1) * s^d < (M + 1)^d`. -/
theorem asymptotic_crossover_explicit_threshold (M s K1 : Nat) (hs1 : 1 ≤ s) (hsM : s < M + 1) :
    ∀ d, 2 * s * s * (K1 + 1) + 2 ≤ d → (d * K1 + 1) * s ^ d < (M + 1) ^ d := by
  have hlin : ∀ m, m * s ^ m ≤ s * (s + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Nat.pow_succ s k, Nat.pow_succ (s + 1) k]
      have h1' : k * s ^ k * s ≤ s * (s + 1) ^ k * s := Nat.mul_le_mul_right s ihk
      have h2 : s ^ k * s ≤ s * (s + 1) ^ k := by
        rw [Nat.mul_comm (s ^ k) s]
        exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left (by omega) k)
      have hL : (k + 1) * (s ^ k * s) = k * s ^ k * s + s ^ k * s := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hR : s * ((s + 1) ^ k * (s + 1)) = s * (s + 1) ^ k * s + s * (s + 1) ^ k := by
        rw [Nat.mul_add ((s + 1) ^ k) s 1, Nat.mul_one, Nat.mul_add, Nat.mul_assoc]
      omega
  have hquad : ∀ n, n * (n - 1) * s ^ n ≤ 2 * s * s * (s + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ q ih =>
      cases q with
      | zero => simp
      | succ r =>
        change (r + 2) * (r + 1) * s ^ (r + 2) ≤ 2 * s * s * (s + 1) ^ (r + 2)
        have ih' : (r + 1) * r * s ^ (r + 1) ≤ 2 * s * s * (s + 1) ^ (r + 1) := by
          simpa only [Nat.add_sub_cancel] using ih
        have h1' : (r + 1) * r * s ^ (r + 1) * s ≤ 2 * s * s * (s + 1) ^ (r + 1) * s :=
          Nat.mul_le_mul_right s ih'
        have h2 : 2 * s * ((r + 1) * s ^ (r + 1)) ≤ 2 * s * (s * (s + 1) ^ (r + 1)) :=
          Nat.mul_le_mul_left (2 * s) (hlin (r + 1))
        have h2' : 2 * (r + 1) * s ^ (r + 1) * s ≤ 2 * s * s * (s + 1) ^ (r + 1) := by
          have e1 : 2 * (r + 1) * s ^ (r + 1) * s = 2 * s * ((r + 1) * s ^ (r + 1)) := by
            rw [Nat.mul_comm (2 * (r + 1) * s ^ (r + 1)) s, Nat.mul_assoc 2 (r + 1),
                Nat.mul_left_comm s 2 ((r + 1) * s ^ (r + 1)), ← Nat.mul_assoc 2 s]
          have e2 : 2 * s * (s * (s + 1) ^ (r + 1)) = 2 * s * s * (s + 1) ^ (r + 1) :=
            (Nat.mul_assoc (2 * s) s ((s + 1) ^ (r + 1))).symm
          rw [e1]
          rw [e2] at h2
          exact h2
        have hL : (r + 2) * (r + 1) * s ^ (r + 2) =
            (r + 1) * r * s ^ (r + 1) * s + 2 * (r + 1) * s ^ (r + 1) * s := by
          rw [Nat.pow_succ s (r + 1), ← Nat.mul_assoc ((r + 2) * (r + 1)),
              Nat.add_mul r 2 (r + 1), Nat.mul_comm r (r + 1), Nat.add_mul, Nat.add_mul]
        have hR : 2 * s * s * (s + 1) ^ (r + 2) =
            2 * s * s * (s + 1) ^ (r + 1) * s + 2 * s * s * (s + 1) ^ (r + 1) := by
          rw [Nat.pow_succ (s + 1) (r + 1), Nat.mul_add ((s + 1) ^ (r + 1)) s 1, Nat.mul_one,
              Nat.mul_add, ← Nat.mul_assoc (2 * s * s)]
        omega
  intro d hd
  have hd_pos : 0 < d := by omega
  have hlt_c : 2 * s * s * (d * K1 + 1) < d * (d - 1) := by
    have h1 : d * K1 + 1 ≤ d * (K1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : 2 * s * s * (d * K1 + 1) ≤ d * (2 * s * s * (K1 + 1)) := by
      have hm := Nat.mul_le_mul_left (2 * s * s) h1
      have hr : 2 * s * s * (d * (K1 + 1)) = d * (2 * s * s * (K1 + 1)) :=
        Nat.mul_left_comm (2 * s * s) d (K1 + 1)
      rw [hr] at hm
      exact hm
    have h3 : 2 * s * s * (K1 + 1) < d - 1 := by omega
    have h4 : d * (2 * s * s * (K1 + 1)) < d * (d - 1) := Nat.mul_lt_mul_of_pos_left h3 hd_pos
    exact Nat.lt_of_le_of_lt h2 h4
  have hs_pow_pos : 0 < s ^ d := Nat.pow_pos (by omega : 0 < s)
  have h1 : 2 * s * s * (d * K1 + 1) * s ^ d < d * (d - 1) * s ^ d :=
    Nat.mul_lt_mul_of_pos_right hlt_c hs_pow_pos
  have h2 := hquad d
  have h3 : 2 * s * s * (s + 1) ^ d ≤ 2 * s * s * (M + 1) ^ d :=
    Nat.mul_le_mul_left (2 * s * s) (Nat.pow_le_pow_left (by omega) d)
  have hL : 2 * s * s * (d * K1 + 1) * s ^ d = 2 * s * s * ((d * K1 + 1) * s ^ d) :=
    Nat.mul_assoc (2 * s * s) (d * K1 + 1) (s ^ d)
  rw [hL] at h1
  have hmul : 2 * s * s * ((d * K1 + 1) * s ^ d) < 2 * s * s * (M + 1) ^ d :=
    Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
  cases Nat.lt_or_ge ((d * K1 + 1) * s ^ d) ((M + 1) ^ d) with
  | inl hlt => exact hlt
  | inr hge =>
    have hcontra := Nat.mul_le_mul_left (2 * s * s) hge
    exact False.elim (Nat.not_le_of_gt hmul hcontra)

/-- **THEOREM 4 (EXACT ASYMPTOTIC CROSSOVER: LINEAR-SHELL GROWTH BEATS EVERY FIXED PRODUCT `s^d` FOR LARGE `d`)**:
    For EVERY `M >= 1`, EVERY `1 <= s < M + 1`, and EVERY shell constant `K1`:
    there EXISTS `d0 : Nat` such that for ALL `d >= d0`, `(d * K1 + 1) * s^d < (M + 1)^d`. -/
theorem asymptotic_crossover_triBehrend_beats_product (M s K1 : Nat) (hs1 : 1 ≤ s) (hsM : s < M + 1) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d → (d * K1 + 1) * s ^ d < (M + 1) ^ d :=
  ⟨2 * s * s * (K1 + 1) + 2, asymptotic_crossover_explicit_threshold M s K1 hs1 hsM⟩

end Erdos142.S5NonConvexGridChromatic
