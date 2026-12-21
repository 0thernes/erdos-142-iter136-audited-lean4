set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M119 — 2D Subgroup Fiber Projection, Rank–Nullity Product, and Lifted-Graph Averaging on `F_5^n × F_5^n`

- **Original atlas filename:** `M03_2DSubspace_FiberProjection_GraphCore.lean`
- **Namespace:** `Erdos142.M03_2DSubspaceFiberGraph`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/elaboration issues: `intFinSum_swap` base-case unfolding,
one-line `have ... := by omega; ...` syntax parses in `intFinSum_base5_split` and
`m03_2d_subgroup_pigeonhole_hot_fiber_shift`, an un-unfolded `f5Add 0 x 0` base case in
`f5Add_zero_right`, `unfold f5Add` over-unfolding in `f5Add_assoc` and
`intFinSum_f5_translate`, an extra `simp` after `rw [h0]` in `f5Add_neg_self`, implicit
metavariables in `rw [intFinSum_congr ...]` in
`m03_2d_subgroup_rank_nullity_card_product` and `m03_2d_subgroup_graph_lift_sum_exact`,
and a misplaced `rw [f5Add_comm]` target in `m03_2d_subgroup_graph_lift_sum_exact`.
No mathematical defects were found in any of the 21 original theorem statements. All 21
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by 8 supplementary theorems proving constructive canonical
section existence (`firstWitness_spec`, `canonSection_spec`), 1D subgroup closure of the
projection and vertical kernel fiber (`projH_isSubgroup1D`, `vertical_fiber_isSubgroup1D`),
strict positivity of subgroup cardinalities (`card1D_pos_of_zero_mem`,
`m03_2d_subgroup_card_pos`), a section-free canonical pigeonhole corollary
(`m03_2d_subgroup_pigeonhole_canonical`), and a concrete non-product tilted 2D subspace
witness on `F_5^2 × F_5^2` (`nonvacuity_m03_2d_subgroup_tilted_f5_2`).

**Exact formal boundary:** This module formalizes in exact integer and base-5 `F_5^n`
arithmetic for every dimension `n : Nat` and every 2D additive subgroup
`H ≤ F_5^n × F_5^n` (automatically an `F_5`-subspace since 5 is prime):
(1) exact coset-fiber uniformity `H h g = true ↔ H 0 (g - g0) = true` whenever `(h, g0) ∈ H`;
(2) exact rank–nullity cardinality factorization `|H| = |projH(H)| * |H_0|`;
(3) exact lifted-graph sum decomposition
`∑_{(h, g) ∈ H} W h g = ∑_{k ∈ H_0} ∑_{h ∈ projH(H)} W h (s h + k)` for any section `s`
of `projH(H)` and any integer-valued weight `W : Nat → Nat → Int`; and
(4) vertical-fiber pigeonhole extraction of an explicit shift `k0 ∈ H_0` with
`Δ ≤ |H_0| * ∑_{h ∈ projH(H)} W h (s h + k0)` whenever `Δ ≤ ∑_{(h, g) ∈ H} W h g`.
Constructive existence of a set-theoretic section `canonSection n H` is proved here;
linear-algebraic construction of a *linear* section `s` (e.g., via Gaussian elimination so
that `h ↦ s h + k0` is affine-linear), bilinear Bogolyubov–Ruzsa / Freiman machinery,
Gowers `U^3(F_5^n)` inverse theory, and 4-AP density bounds are external to this module.
-/

namespace Erdos142.M03_2DSubspaceFiberGraph

/-! ### Part 1: Finite Sums over `Int` & `F_5^n` Group Arithmetic -/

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
    rw [intFinSum_mul_left c f k, Int.mul_add]

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k, Int.add_mul]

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
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    simp only [f5Neg]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [f5Add]
    simp at hx
    omega
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, f5Add_neg_self n (x / 5)]
    omega

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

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
        simp only [f5Add]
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
      | ⟨1, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨2, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨3, _⟩ =>
        simp [intFinSum]
        omega
      | ⟨4, _⟩ =>
        simp [intFinSum]
        omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

/-! ### Part 2: 2D Subgroups, Fiber Projection & Main Theorems 1–4 -/

structure IsSubgroup2D (n : Nat) (H : Nat → Nat → Bool) : Prop where
  zero_mem : H 0 0 = true
  add_mem  : ∀ h1 g1 h2 g2, h1 < 5 ^ n → g1 < 5 ^ n → h2 < 5 ^ n → g2 < 5 ^ n →
               H h1 g1 = true → H h2 g2 = true → H (f5Add n h1 h2) (f5Add n g1 g2) = true
  neg_mem  : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → H (f5Neg n h) (f5Neg n g) = true

def projH (n : Nat) (H : Nat → Nat → Bool) (h : Nat) : Bool :=
  (List.range (5 ^ n)).any (fun g => H h g)

def card1D (n : Nat) (S : Nat → Bool) : Int :=
  intFinSum (fun x => if S x then 1 else 0) (5 ^ n)

def card2D (n : Nat) (H : Nat → Nat → Bool) : Int :=
  intFinSum (fun h => intFinSum (fun g => if H h g then 1 else 0) (5 ^ n)) (5 ^ n)

/-- **MAIN THEOREM 1 (EXACT COSET-FIBER UNIFORMITY FOR ANY 2D SUBGROUP `H <= F_5^n × F_5^n`)**:
    If `H h g0 = true`, then for EVERY `g < 5^n`:
      `H h g = true ↔ H 0 (f5Sub n g g0) = true`. -/
theorem m03_2d_subgroup_fiber_coset_uniformity (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (h g0 g : Nat) (hh : h < 5 ^ n) (hg0 : g0 < 5 ^ n) (hg : g < 5 ^ n) (hmem : H h g0 = true) :
    H h g = true ↔ H 0 (f5Sub n g g0) = true := by
  constructor
  · intro hhg
    have hneg := hH.neg_mem h g0 hh hg0 hmem
    have hadd := hH.add_mem h g (f5Neg n h) (f5Neg n g0) hh hg (f5Neg_lt n h) (f5Neg_lt n g0) hhg hneg
    rw [f5Add_neg_self] at hadd
    exact hadd
  · intro hk
    have hadd := hH.add_mem 0 (f5Sub n g g0) h g0 (Nat.pow_pos (by omega)) (f5Add_lt n _ _) hh hg0 hk hmem
    rw [f5Add_comm n 0 h, f5Add_zero_right n h hh, f5Sub_add_cancel n g g0 hg] at hadd
    exact hadd

/-- **MAIN THEOREM 2 (EXACT 2D RANK-NULLITY PRODUCT `|H| = |projH(H)| * |H_0|`)**:
    For EVERY 2D subgroup `H <= F_5^n × F_5^n`:
      `card2D n H = card1D n (projH n H) * card1D n (H 0)`. -/
theorem m03_2d_subgroup_rank_nullity_card_product (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H) :
    card2D n H = card1D n (projH n H) * card1D n (H 0) := by
  unfold card2D card1D
  rw [← intFinSum_mul_right]
  apply intFinSum_congr (5 ^ n)
  intro h hh
  cases hp : projH n H h
  · simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
    have hz : intFinSum (fun g => if H h g = true then (1 : Int) else 0) (5 ^ n) =
              intFinSum (fun _ => (0 : Int)) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro g hg
      cases hhg : H h g
      · rfl
      · exfalso
        unfold projH at hp
        have hex : (List.range (5 ^ n)).any (fun u => H h u) = true :=
          List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg, hhg⟩
        rw [hex] at hp
        cases hp
    rw [hz, intFinSum_zero]
  · simp only [ite_true, Int.one_mul]
    unfold projH at hp
    rw [List.any_eq_true] at hp
    match hp with
    | ⟨g0, hg0m, hmem⟩ =>
      have hg0 := List.mem_range.mp hg0m
      have hcongr : intFinSum (fun g => if H h g = true then (1 : Int) else 0) (5 ^ n) =
                    intFinSum (fun g => if H 0 (f5Sub n g g0) = true then (1 : Int) else 0) (5 ^ n) := by
        apply intFinSum_congr (5 ^ n)
        intro g hg
        have hiff := m03_2d_subgroup_fiber_coset_uniformity n H hH h g0 g hh hg0 hg hmem
        cases h1 : H h g
        · cases h2 : H 0 (f5Sub n g g0)
          · rfl
          · exfalso
            have ht := hiff.mpr h2
            rw [h1] at ht
            cases ht
        · rw [hiff.mp h1]
      rw [hcongr]
      unfold f5Sub
      exact intFinSum_f5_translate (fun k => if H 0 k then 1 else 0) n (f5Neg n g0)

/-- **MAIN THEOREM 3 (EXACT LIFTED-GRAPH SUM DECOMPOSITION FOR ANY 2D SUBGROUP `H <= F_5^n × F_5^n`)**:
    Given ANY section `s : Nat → Nat` (`∀ h < 5^n, projH n H h = true → s h < 5^n ∧ H h (s h) = true`)
    and ANY 2D weight `W : Nat → Nat → Int`:
      `∑_{(h, g) ∈ H} W h g = ∑_{k ∈ H_0} ∑_{h ∈ projH(H)} W h (s h + k)`. -/
theorem m03_2d_subgroup_graph_lift_sum_exact (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (s : Nat → Nat) (W : Nat → Nat → Int)
    (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true) :
    intFinSum (fun h => intFinSum (fun g => if H h g then W h g else 0) (5 ^ n)) (5 ^ n) =
    intFinSum (fun k => if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) (5 ^ n) := by
  have hR_sw : intFinSum (fun k => if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) (5 ^ n) =
      intFinSum (fun h => intFinSum (fun k => if projH n H h && H 0 k then W h (f5Add n (s h) k) else 0) (5 ^ n)) (5 ^ n) := by
    have h1 : ∀ k, (if H 0 k then intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n) else 0) =
        intFinSum (fun h => if projH n H h && H 0 k then W h (f5Add n (s h) k) else 0) (5 ^ n) := by
      intro k
      cases H 0 k
      · simp [intFinSum_zero]
      · simp
    rw [intFinSum_congr (5 ^ n) (fun k _ => h1 k), intFinSum_swap]
  rw [hR_sw]
  apply intFinSum_congr (5 ^ n)
  intro h hh
  cases hp : projH n H h
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, intFinSum_zero]
    have hz : intFinSum (fun g => if H h g = true then W h g else 0) (5 ^ n) =
              intFinSum (fun _ => (0 : Int)) (5 ^ n) := by
      apply intFinSum_congr (5 ^ n)
      intro g hg
      cases hhg : H h g
      · rfl
      · exfalso
        unfold projH at hp
        have hex : (List.range (5 ^ n)).any (fun u => H h u) = true :=
          List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg, hhg⟩
        rw [hex] at hp
        cases hp
    rw [hz, intFinSum_zero]
  · simp only [Bool.true_and]
    have hs := hsec h hh hp
    rw [← intFinSum_f5_translate (fun g => if H h g then W h g else 0) n (s h)]
    apply intFinSum_congr (5 ^ n)
    intro k hk
    rw [f5Add_comm n k (s h)]
    have hiff := m03_2d_subgroup_fiber_coset_uniformity n H hH h (s h) (f5Add n (s h) k) hh hs.1 (f5Add_lt n _ _) hs.2
    have hsub : f5Sub n (f5Add n (s h) k) (s h) = k := by
      rw [f5Add_comm n (s h) k]
      exact f5Add_sub_cancel n k (s h) hk
    rw [hsub] at hiff
    cases h1 : H h (f5Add n (s h) k)
    · cases h2 : H 0 k
      · rfl
      · exfalso
        have ht := hiff.mpr h2
        rw [h1] at ht
        cases ht
    · rw [hiff.mp h1]

/-- **MAIN THEOREM 4 (HOT VERTICAL-FIBER GRAPH-TRANSLATE EXTRACTION)**:
    If `H <= F_5^n × F_5^n` is a 2D subgroup with section `s` and `Δ <= ∑_{(h, g) ∈ H} W h g`,
    then THERE EXISTS an explicit vertical shift `k0 < 5^n` with `H 0 k0 = true` such that:
      `Δ <= card1D n (H 0) * ∑_{h ∈ projH(H)} W h (s h + k0)`. -/
theorem m03_2d_subgroup_pigeonhole_hot_fiber_shift (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (s : Nat → Nat) (W : Nat → Nat → Int) (Δ : Int)
    (hsec : ∀ h, h < 5 ^ n → projH n H h = true → s h < 5 ^ n ∧ H h (s h) = true)
    (hΔ : Δ <= intFinSum (fun h => intFinSum (fun g => if H h g then W h g else 0) (5 ^ n)) (5 ^ n)) :
    ∃ k0, k0 < 5 ^ n ∧ H 0 k0 = true ∧
      Δ <= card1D n (H 0) * intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k0) else 0) (5 ^ n) := by
  let val : Nat → Int := fun k => intFinSum (fun h => if projH n H h then W h (f5Add n (s h) k) else 0) (5 ^ n)
  have hex_max : ∀ K, 0 < K → H 0 0 = true →
      ∃ k0, k0 < K ∧ H 0 k0 = true ∧ ∀ k, k < K → H 0 k = true → val k <= val k0 := by
    intro K
    induction K with
    | zero =>
      intro h
      omega
    | succ r ih =>
      intro _ h00
      cases r with
      | zero =>
        refine ⟨0, by omega, h00, ?_⟩
        intro k hk _
        have hk0 : k = 0 := by omega
        subst hk0
        exact Int.le_refl _
      | succ s' =>
        match ih (by omega) h00 with
        | ⟨k0, hk0, hmem0, hmax0⟩ =>
          cases hH_last : H 0 (s' + 1)
          · refine ⟨k0, by omega, hmem0, ?_⟩
            intro k hk hHk
            if he : k = s' + 1 then
              subst he
              rw [hH_last] at hHk
              cases hHk
            else
              exact hmax0 k (by omega) hHk
          · if hcmp : val k0 <= val (s' + 1) then
              refine ⟨s' + 1, by omega, hH_last, ?_⟩
              intro k hk hHk
              if he : k = s' + 1 then
                subst he
                exact Int.le_refl _
              else
                exact Int.le_trans (hmax0 k (by omega) hHk) hcmp
            else
              refine ⟨k0, by omega, hmem0, ?_⟩
              intro k hk hHk
              if he : k = s' + 1 then
                subst he
                omega
              else
                exact hmax0 k (by omega) hHk
  match hex_max (5 ^ n) (Nat.pow_pos (by omega)) hH.zero_mem with
  | ⟨k0, hk0, hmem0, hmax⟩ =>
    refine ⟨k0, hk0, hmem0, ?_⟩
    rw [m03_2d_subgroup_graph_lift_sum_exact n H hH s W hsec] at hΔ
    have hub : intFinSum (fun k => if H 0 k then val k else 0) (5 ^ n) <= card1D n (H 0) * val k0 := by
      unfold card1D
      rw [← intFinSum_mul_right]
      apply intFinSum_mono (5 ^ n)
      intro k hk
      cases hHk : H 0 k
      · simp
      · simp only [ite_true, Int.one_mul]
        exact hmax k hk hHk
    exact Int.le_trans hΔ hub

/-! ### Part 3: Constructive Section Existence, 1D Subgroup Structure & Concrete Non-Vacuity Witness -/

def firstWitness (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if p k then k else firstWitness p k

theorem firstWitness_spec (p : Nat → Bool) :
    ∀ k, (∃ g, g < k ∧ p g = true) → firstWitness p k < k ∧ p (firstWitness p k) = true
  | 0, ⟨_, hg, _⟩ => absurd hg (Nat.not_lt_zero _)
  | k + 1, ⟨g, hg, hpg⟩ => by
    simp only [firstWitness]
    cases hpk : p k
    · simp only [Bool.false_eq_true, ite_false]
      have hgk : g < k := by
        if he : g = k then
          subst he
          rw [hpk] at hpg
          cases hpg
        else
          omega
      have ih := firstWitness_spec p k ⟨g, hgk, hpg⟩
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    · simp only [ite_true]
      exact ⟨Nat.lt_succ_self k, hpk⟩

def canonSection (n : Nat) (H : Nat → Nat → Bool) (h : Nat) : Nat :=
  firstWitness (fun g => H h g) (5 ^ n)

/-- Constructive existence of a section for every `n : Nat` and `H : Nat → Nat → Bool`,
    discharging the `hsec` hypothesis of Theorems 3 and 4 without `Classical.choice`. -/
theorem canonSection_spec (n : Nat) (H : Nat → Nat → Bool) :
    ∀ h, h < 5 ^ n → projH n H h = true → canonSection n H h < 5 ^ n ∧ H h (canonSection n H h) = true := by
  intro h _ hp
  unfold projH at hp
  rw [List.any_eq_true] at hp
  match hp with
  | ⟨g, hgm, hmem⟩ =>
    exact firstWitness_spec (fun u => H h u) (5 ^ n) ⟨g, List.mem_range.mp hgm, hmem⟩

structure IsSubgroup1D (n : Nat) (S : Nat → Bool) : Prop where
  zero_mem : S 0 = true
  add_mem  : ∀ x y, x < 5 ^ n → y < 5 ^ n → S x = true → S y = true → S (f5Add n x y) = true
  neg_mem  : ∀ x, x < 5 ^ n → S x = true → S (f5Neg n x) = true

theorem projH_isSubgroup1D (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H) :
    IsSubgroup1D n (projH n H) where
  zero_mem := by
    unfold projH
    exact List.any_eq_true.mpr ⟨0, List.mem_range.mpr (Nat.pow_pos (by omega)), hH.zero_mem⟩
  add_mem := by
    intro h1 h2 hh1 hh2 hp1 hp2
    unfold projH at hp1 hp2 ⊢
    rw [List.any_eq_true] at hp1 hp2
    match hp1, hp2 with
    | ⟨g1, hg1m, hm1⟩, ⟨g2, hg2m, hm2⟩ =>
      have hg1 := List.mem_range.mp hg1m
      have hg2 := List.mem_range.mp hg2m
      exact List.any_eq_true.mpr
        ⟨f5Add n g1 g2, List.mem_range.mpr (f5Add_lt n g1 g2),
         hH.add_mem h1 g1 h2 g2 hh1 hg1 hh2 hg2 hm1 hm2⟩
  neg_mem := by
    intro h hh hp
    unfold projH at hp ⊢
    rw [List.any_eq_true] at hp
    match hp with
    | ⟨g, hgm, hm⟩ =>
      have hg := List.mem_range.mp hgm
      exact List.any_eq_true.mpr
        ⟨f5Neg n g, List.mem_range.mpr (f5Neg_lt n g),
         hH.neg_mem h g hh hg hm⟩

theorem vertical_fiber_isSubgroup1D (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H) :
    IsSubgroup1D n (H 0) where
  zero_mem := hH.zero_mem
  add_mem := by
    intro g1 g2 hg1 hg2 hm1 hm2
    have h0lt : 0 < 5 ^ n := Nat.pow_pos (by omega)
    have hadd := hH.add_mem 0 g1 0 g2 h0lt hg1 h0lt hg2 hm1 hm2
    rw [f5Add_zero_right n 0 h0lt] at hadd
    exact hadd
  neg_mem := by
    intro g hg hm
    have h0lt : 0 < 5 ^ n := Nat.pow_pos (by omega)
    have hneg := hH.neg_mem 0 g h0lt hg hm
    have hneg0 : f5Neg n 0 = 0 := by
      have h := f5Add_neg_self n 0
      rw [f5Add_comm n 0 (f5Neg n 0), f5Add_zero_right n (f5Neg n 0) (f5Neg_lt n 0)] at h
      exact h
    rw [hneg0] at hneg
    exact hneg

theorem card1D_pos_of_zero_mem (n : Nat) (S : Nat → Bool) (h0 : S 0 = true) :
    1 <= card1D n S := by
  unfold card1D
  have hge : ∀ K, 0 < K → 1 <= intFinSum (fun x => if S x then (1 : Int) else 0) K := by
    intro K
    induction K with
    | zero =>
      intro h
      omega
    | succ r ih =>
      intro _
      cases r with
      | zero =>
        simp [intFinSum, h0]
      | succ s' =>
        have hprev := ih (by omega)
        change 1 <= intFinSum (fun x => if S x then (1 : Int) else 0) (s' + 1) +
            (if S (s' + 1) then (1 : Int) else 0)
        cases S (s' + 1)
        · simp only [Bool.false_eq_true, ite_false]
          omega
        · simp only [ite_true]
          omega
  exact hge (5 ^ n) (Nat.pow_pos (by omega))

theorem m03_2d_subgroup_card_pos (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H) :
    1 <= card1D n (projH n H) ∧ 1 <= card1D n (H 0) ∧ 1 <= card2D n H := by
  have hp : 1 <= card1D n (projH n H) :=
    card1D_pos_of_zero_mem n (projH n H) (projH_isSubgroup1D n H hH).zero_mem
  have hv : 1 <= card1D n (H 0) :=
    card1D_pos_of_zero_mem n (H 0) hH.zero_mem
  have hprod := m03_2d_subgroup_rank_nullity_card_product n H hH
  have h2 : 1 <= card2D n H := by
    rw [hprod]
    have hmul := Int.mul_le_mul hp hv (by omega) (by omega)
    omega
  exact ⟨hp, hv, h2⟩

/-- Section-free corollary of Main Theorem 4 obtained by instantiating `s := canonSection n H`. -/
theorem m03_2d_subgroup_pigeonhole_canonical (n : Nat) (H : Nat → Nat → Bool) (hH : IsSubgroup2D n H)
    (W : Nat → Nat → Int) (Δ : Int)
    (hΔ : Δ <= intFinSum (fun h => intFinSum (fun g => if H h g then W h g else 0) (5 ^ n)) (5 ^ n)) :
    ∃ k0, k0 < 5 ^ n ∧ H 0 k0 = true ∧
      Δ <= card1D n (H 0) * intFinSum (fun h => if projH n H h then W h (f5Add n (canonSection n H h) k0) else 0) (5 ^ n) :=
  m03_2d_subgroup_pigeonhole_hot_fiber_shift n H hH (canonSection n H) W Δ (canonSection_spec n H) hΔ

/-- Concrete non-product tilted 2D subspace of `F_5^2 × F_5^2`:
    `H = { ((h_0, 0), (2 * h_0, g_1)) : h_0, g_1 ∈ F_5 }`, with `|projH(H)| = 5`, `|H_0| = 5`, `|H| = 25`. -/
def tiltedH2 (h g : Nat) : Bool :=
  (h / 5 == 0) && (g % 5 == (2 * (h % 5)) % 5)

def tiltedSec2 (h : Nat) : Nat :=
  (2 * (h % 5)) % 5

def tiltedW2 (h g : Nat) : Int :=
  if g / 5 == 3 then (10 + Int.ofNat (h % 5)) else 1

/-- Non-vacuity and non-product witness for all four main theorems on `F_5^2 × F_5^2`:
    `tiltedH2` is a genuine tilted (non-Cartesian-product) 2D subgroup with linear section
    `tiltedSec2`, `|projH| = 5`, `|H_0| = 5`, `|H| = 25`, total weight `80`, and a uniquely
    forced hot vertical shift `k0 = 15` (weight `60`, scaled `5 * 60 = 300 >= 80`). -/
theorem nonvacuity_m03_2d_subgroup_tilted_f5_2 :
    IsSubgroup2D 2 tiltedH2 ∧
    (projH 2 tiltedH2 1 = true ∧ tiltedH2 0 0 = true ∧ tiltedH2 1 0 = false) ∧
    (∀ h, h < 5 ^ 2 → projH 2 tiltedH2 h = true → tiltedSec2 h < 5 ^ 2 ∧ tiltedH2 h (tiltedSec2 h) = true) ∧
    card1D 2 (projH 2 tiltedH2) = 5 ∧
    card1D 2 (tiltedH2 0) = 5 ∧
    card2D 2 tiltedH2 = 25 ∧
    intFinSum (fun h => intFinSum (fun g => if tiltedH2 h g then tiltedW2 h g else 0) (5 ^ 2)) (5 ^ 2) = 80 ∧
    (∃ k0, k0 < 5 ^ 2 ∧ tiltedH2 0 k0 = true ∧
      80 <= card1D 2 (tiltedH2 0) *
        intFinSum (fun h => if projH 2 tiltedH2 h then tiltedW2 h (f5Add 2 (tiltedSec2 h) k0) else 0) (5 ^ 2)) := by
  have hsub : IsSubgroup2D 2 tiltedH2 := {
    zero_mem := by decide
    add_mem := by
      intro h1 g1 h2 g2 _ _ _ _ hm1 hm2
      unfold tiltedH2 at hm1 hm2 ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hm1 hm2 ⊢
      simp only [f5Add]
      have hd_h : ((h1 % 5 + h2 % 5) % 5 + 5 * (((h1 / 5 % 5 + h2 / 5 % 5) % 5) + 5 * 0)) / 5 = 0 := by
        rw [hm1.1, hm2.1]
        omega
      have hm_h : ((h1 % 5 + h2 % 5) % 5 + 5 * (((h1 / 5 % 5 + h2 / 5 % 5) % 5) + 5 * 0)) % 5 =
          (h1 % 5 + h2 % 5) % 5 := by omega
      have hm_g : ((g1 % 5 + g2 % 5) % 5 + 5 * (((g1 / 5 % 5 + g2 / 5 % 5) % 5) + 5 * 0)) % 5 =
          (g1 % 5 + g2 % 5) % 5 := by omega
      refine ⟨hd_h, ?_⟩
      rw [hm_g, hm_h, hm1.2, hm2.2]
      omega
    neg_mem := by
      intro h g _ _ hm
      unfold tiltedH2 at hm ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hm ⊢
      simp only [f5Neg]
      have hd_h : ((5 - h % 5) % 5 + 5 * ((5 - h / 5 % 5) % 5 + 5 * 0)) / 5 = 0 := by
        rw [hm.1]
        omega
      have hm_h : ((5 - h % 5) % 5 + 5 * ((5 - h / 5 % 5) % 5 + 5 * 0)) % 5 = (5 - h % 5) % 5 := by omega
      have hm_g : ((5 - g % 5) % 5 + 5 * ((5 - g / 5 % 5) % 5 + 5 * 0)) % 5 = (5 - g % 5) % 5 := by omega
      refine ⟨hd_h, ?_⟩
      rw [hm_g, hm_h, hm.2]
      omega
  }
  have hproj_iff : ∀ h, h < 25 → projH 2 tiltedH2 h = (h / 5 == 0) := by
    intro h _
    cases hdiv : (h / 5 == 0)
    · cases hp : projH 2 tiltedH2 h
      · rfl
      · exfalso
        unfold projH at hp
        rw [List.any_eq_true] at hp
        match hp with
        | ⟨g, _, hm⟩ =>
          unfold tiltedH2 at hm
          rw [hdiv] at hm
          cases hm
    · unfold projH
      apply List.any_eq_true.mpr
      refine ⟨(2 * (h % 5)) % 5, List.mem_range.mpr (by omega), ?_⟩
      unfold tiltedH2
      simp only [hdiv, Bool.true_and, beq_iff_eq]
      omega
  have hsec : ∀ h, h < 5 ^ 2 → projH 2 tiltedH2 h = true →
      tiltedSec2 h < 5 ^ 2 ∧ tiltedH2 h (tiltedSec2 h) = true := by
    intro h hh hp
    rw [hproj_iff h hh] at hp
    unfold tiltedSec2 tiltedH2
    refine ⟨by omega, ?_⟩
    simp only [hp, Bool.true_and, beq_iff_eq]
    omega
  have hcard_proj : card1D 2 (projH 2 tiltedH2) = 5 := by
    unfold card1D
    have hcongr : intFinSum (fun x => if projH 2 tiltedH2 x = true then (1 : Int) else 0) (5 ^ 2) =
                  intFinSum (fun x => if (x / 5 == 0) = true then (1 : Int) else 0) (5 ^ 2) :=
      intFinSum_congr 25 (fun x hx => by rw [hproj_iff x hx])
    rw [hcongr]
    decide
  have hcard_v : card1D 2 (tiltedH2 0) = 5 := by decide
  have hcard_2d : card2D 2 tiltedH2 = 25 := by
    rw [m03_2d_subgroup_rank_nullity_card_product 2 tiltedH2 hsub, hcard_proj, hcard_v]
    decide
  have hsum_eq :
      intFinSum (fun h => intFinSum (fun g => if tiltedH2 h g then tiltedW2 h g else 0) (5 ^ 2)) (5 ^ 2) = 80 := by
    rw [m03_2d_subgroup_graph_lift_sum_exact 2 tiltedH2 hsub tiltedSec2 tiltedW2 hsec]
    have hinner : ∀ k, k < 25 →
        (if tiltedH2 0 k = true then
          intFinSum (fun h => if projH 2 tiltedH2 h = true then tiltedW2 h (f5Add 2 (tiltedSec2 h) k) else 0) 25
        else 0) =
        (if tiltedH2 0 k = true then
          intFinSum (fun h => if (h / 5 == 0) = true then tiltedW2 h (f5Add 2 (tiltedSec2 h) k) else 0) 25
        else 0) := by
      intro k _
      cases tiltedH2 0 k
      · rfl
      · simp only [ite_true]
        exact intFinSum_congr 25 (fun h hh => by rw [hproj_iff h hh])
    rw [intFinSum_congr 25 hinner]
    decide
  have hpig := m03_2d_subgroup_pigeonhole_hot_fiber_shift 2 tiltedH2 hsub tiltedSec2 tiltedW2 80 hsec (by rw [hsum_eq]; exact Int.le_refl 80)
  have hnonprod : projH 2 tiltedH2 1 = true ∧ tiltedH2 0 0 = true ∧ tiltedH2 1 0 = false := by
    refine ⟨?_, by decide, by decide⟩
    rw [hproj_iff 1 (by omega)]
    decide
  exact ⟨hsub, hnonprod, hsec, hcard_proj, hcard_v, hcard_2d, hsum_eq, hpig⟩

end Erdos142.M03_2DSubspaceFiberGraph
