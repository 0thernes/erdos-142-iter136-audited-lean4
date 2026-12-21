set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M075 — Composite-Torsion Collapse, `AG(3, q)` Counting Bounds, and Exact `r_4^{proper}((Z/4Z)^2) = 10`

- **Original atlas filename:** `M17_M18_CompositeTorsion_AG3q_Core.lean`
- **Namespace:** `Erdos142.M17M18CompositeAG3q`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** All 11 original theorem statements in the raw draft
are mathematically true and non-vacuous; every original definition and theorem
signature is preserved verbatim without weakening in standalone zero-import Lean 4.36.0
Core. The raw draft failed Lean 4.36.0 compilation for three syntactic/tactic reasons:
(1) `natFinSum_swap` simplified inside the inner lambda in the `0, k` case before
`rw [ihr]`; (2) `ag3q_parallel_line_ub` invoked `grind` with `cardAG3` unfolded while
`vertLineCard` remained folded in `hs`; and (3) `even_torsion_2ap_coset_collapse`
chained `; rw [he]; ...` on the same line after `by omega`, causing those tactics to
parse inside the `have` sub-proof.

**Exact formal boundary & prose/completeness clarifications:**
1. **Part 1 (`M17`):** `ag3q_parallel_plane_fiber_ub`, `ag3q_parallel_line_ub`,
   `ag3q_cap_pencil_ub`, and `ag3q_bose_plane_pencil_cap_ub` are abstract finite-sum
   counting implications conditional on explicit per-plane or per-line bounds
   (paired here with sharpness and non-vacuity witnesses for all parameters). They do
   not formalize finite-field `F_q` arithmetic, affine incidence geometry of `AG(3, q)`,
   Bose's 1947 2D oval theorem, or Qvist's 1952 ovoid theorem. In particular, while the
   formal statement `ag3q_bose_plane_pencil_cap_ub` is true for every `q >= 1` given
   its hypothesis `hbose`, the raw prose overstated geometric generality by asserting
   that Bose's 2D oval bound `<= q + 1` and the resulting cap bound `<= q^2 + 1` apply
   to every `q >= 1`: in characteristic 2 (even prime powers `q = 2^r`), `AG(2, q)`
   contains hyperovals of size `q + 2` (violating `planeOtherCnt p <= q - 1`), and in
   `AG(3, 2) = F_2^3` every affine line has only 2 points so the full 8-point cube is
   trivially 3-collinear-free (`8 > 2^2 + 1 = 5`, recorded in
   `ag3_2_full_cube_exceeds_bose_bound`; for even `q >= 4`, `|A| <= q^2 + 1` holds by
   Qvist's theorem rather than the per-plane `q + 1` bound, and `AG(3, 1)` has only 1
   point).
2. **Part 2 (`M18` & `M19`):** `even_torsion_2ap_coset_collapse` unconditionally proves
   that avoiding order-2 pairs `{r, r + m}` in `Z/(2m)Z` forces `|A| <= m` (attained
   with equality, and instantiated to `<= 8` on `(Z/4Z)^2` via order-2 step `d = 8` in
   `z4_2_order2_step8_collapse`). Whereas the raw Part 2 header announced
   `Exact Machine-Checked r_4^{proper}((Z/4Z)^2) = 10` while proving only the 10-point
   lower-bound witness `z4_2_witness10_is_proper_4ap_free`, this audited module closes
   that proof gap completely: we verify `z4_2_order4_iff_four_distinct` (characterizing
   order-4 steps as genuine 4-distinct-element APs), prove the matching universal upper
   bound `z4_2_proper_4ap_free_ub` (`<= 10` for every proper-4-AP-free `A : Nat -> Bool`
   via a structural parity-class pairing decomposition of the 24 proper 4-APs), classify
   the `(4, 2, 2, 2)` parity profile of every size-10 witness
   (`z4_2_proper_4ap_free_max_profile`), and package the exact extremal identity in
   `z4_2_r4_proper_eq_10`.
-/

namespace Erdos142.M17M18CompositeAG3q


/-! ### Part 1: Finite Sums & Universal `AG(3, q)` Affine Fiber/Line Upper Bounds (`M17`) -/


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


theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by simp [natFinSum]
  | k + 1 => by simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]


theorem natFinSum_mono {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → natFinSum f k <= natFinSum g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [natFinSum]
    have h1 := natFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega


theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega


theorem natFinSum_swap (F : Nat → Nat → Nat) :
    ∀ m k, natFinSum (fun i => natFinSum (fun j => F i j) k) m =
           natFinSum (fun j => natFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [natFinSum]
    rw [natFinSum_zero]
  | m + 1, k => by
    simp only [natFinSum]
    rw [natFinSum_swap F m k, natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]


theorem natFinSum_split (f : Nat → Nat) (m : Nat) :
    ∀ k, natFinSum f (m + k) = natFinSum f m + natFinSum (fun r => f (m + r)) k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    have he : m + (k + 1) = (m + k) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f m k]
    omega


theorem natFinSum_lt_indicator (m : Nat) :
    ∀ q, m <= q → natFinSum (fun i => if decide (i < m) then 1 else 0) q = m
  | 0, h => by
    have hm : m = 0 := by omega
    subst hm
    rfl
  | q + 1, h => by
    simp only [natFinSum]
    by_cases hmq : m <= q
    · have hnot : ¬ (q < m) := by omega
      rw [natFinSum_lt_indicator m q hmq]
      simp [hnot]
    · have hmeq : m = q + 1 := by omega
      subst hmeq
      have hlt : q < q + 1 := Nat.lt_succ_self q
      have hprev : natFinSum (fun i => if decide (i < q + 1) then 1 else 0) q =
                   natFinSum (fun _ => 1) q :=
        natFinSum_congr q (fun i hi => by
          have hi' : i < q + 1 := Nat.lt_succ_of_lt hi
          simp [hi'])
      rw [hprev, natFinSum_const, Nat.mul_one]
      simp [hlt]


def cardAG3 (q : Nat) (A : Nat → Nat → Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun y => natFinSum (fun z => if A x y z then 1 else 0) q) q) q


def planeSliceCard (q : Nat) (A : Nat → Nat → Nat → Bool) (z : Nat) : Nat :=
  natFinSum (fun x => natFinSum (fun y => if A x y z then 1 else 0) q) q


def vertLineCard (q : Nat) (A : Nat → Nat → Nat → Bool) (x y : Nat) : Nat :=
  natFinSum (fun z => if A x y z then 1 else 0) q


/-- **MAIN M17 THEOREM 1 (UNIVERSAL `AG(3, q)` PARALLEL-PLANE FIBER UPPER BOUND)**:
    If every horizontal slice `z < q` has `planeSliceCard q A z <= M2`, then
    `cardAG3 q A <= q * M2`. -/
theorem ag3q_parallel_plane_fiber_ub (q M2 : Nat) (A : Nat → Nat → Nat → Bool)
    (hplane : ∀ z, z < q → planeSliceCard q A z <= M2) :
    cardAG3 q A <= q * M2 := by
  unfold cardAG3
  have hsw : natFinSum (fun x => natFinSum (fun y => natFinSum (fun z => if A x y z then 1 else 0) q) q) q =
             natFinSum (fun z => planeSliceCard q A z) q := by
    rw [natFinSum_congr q (fun x _ => natFinSum_swap _ q q), natFinSum_swap]
    rfl
  rw [hsw]
  have hs := natFinSum_mono q hplane
  rw [natFinSum_const] at hs
  exact hs


/-- **MAIN M17 THEOREM 2 (UNIVERSAL `AG(3, q)` PARALLEL-LINE UPPER BOUND)**:
    If every vertical line `(x, y)` (`x, y < q`) has `vertLineCard q A x y <= m`, then
    `cardAG3 q A <= q * q * m`. -/
theorem ag3q_parallel_line_ub (q m : Nat) (A : Nat → Nat → Nat → Bool)
    (hline : ∀ x y, x < q → y < q → vertLineCard q A x y <= m) :
    cardAG3 q A <= q * q * m := by
  unfold cardAG3
  have hs := natFinSum_mono q (fun x hx => natFinSum_mono q (fun y hy => hline x y hx hy))
  simp only [natFinSum_const] at hs
  unfold vertLineCard at hs
  rw [Nat.mul_assoc]
  exact hs


/-- **MAIN M17 THEOREM 3 (ABSTRACT `AG(3, q)` PENCIL-OF-LINES COUNTING BOUND)**:
    Given counts `lineOtherCnt l <= 1` for `l < q^2 + q + 1`, we have
    `1 + natFinSum lineOtherCnt (q^2 + q + 1) <= q^2 + q + 2`. -/
theorem ag3q_cap_pencil_ub (q : Nat) (lineOtherCnt : Nat → Nat)
    (hcap : ∀ l, l < q * q + q + 1 → lineOtherCnt l <= 1) :
    1 + natFinSum lineOtherCnt (q * q + q + 1) <= q * q + q + 2 := by
  have hs := natFinSum_mono (q * q + q + 1) hcap
  rw [natFinSum_const, Nat.mul_one] at hs
  omega


/-- **MAIN M17 THEOREM 4 (ABSTRACT PLANE-PENCIL CAP COUNTING BOUND)**:
    Given `1 <= q` and per-plane counts `planeOtherCnt p <= q - 1` for `p < q + 1`,
    we have `2 + natFinSum planeOtherCnt (q + 1) <= q * q + 1`.
    Note: geometrically, the per-plane Bose 2D oval bound `<= q + 1` (hence `<= q - 1`
    other points per plane through a secant line) applies to odd prime powers `q >= 3`;
    even prime powers contain 2D hyperovals of size `q + 2`. -/
theorem ag3q_bose_plane_pencil_cap_ub (q : Nat) (hq : 1 <= q) (planeOtherCnt : Nat → Nat)
    (hbose : ∀ p, p < q + 1 → planeOtherCnt p <= q - 1) :
    2 + natFinSum planeOtherCnt (q + 1) <= q * q + 1 := by
  have hs := natFinSum_mono (q + 1) hbose
  rw [natFinSum_const] at hs
  have hid : 2 + (q + 1) * (q - 1) = q * q + 1 := by
    cases q with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
  omega


/-! ### Non-Vacuity, Sharpness, and Characteristic-2 Scope Clarification for Part 1 -/


/-- Non-vacuity and exact sharpness of `ag3q_parallel_plane_fiber_ub`: for every `q` and
    every `m <= q`, the horizontal slab `y < m` satisfies `planeSliceCard q A z = q * m`
    and attains `cardAG3 q A = q * (q * m)`. -/
theorem nonvacuity_ag3q_parallel_plane_fiber_ub (q m : Nat) (hm : m <= q) :
    ∃ A : Nat → Nat → Nat → Bool,
      (∀ z, z < q → planeSliceCard q A z <= q * m) ∧
      cardAG3 q A = q * (q * m) := by
  refine ⟨fun _ y _ => decide (y < m), ?_, ?_⟩
  · intro z _
    unfold planeSliceCard
    have hy : ∀ x, x < q → natFinSum (fun y => if decide (y < m) then 1 else 0) q = m :=
      fun _ _ => natFinSum_lt_indicator m q hm
    rw [natFinSum_congr q hy, natFinSum_const]
    exact Nat.le_refl (q * m)
  · unfold cardAG3
    have hsw : natFinSum (fun x => natFinSum (fun y => natFinSum (fun z => if decide (y < m) then 1 else 0) q) q) q =
               natFinSum (fun z => planeSliceCard q (fun _ y _ => decide (y < m)) z) q := by
      rw [natFinSum_congr q (fun x _ => natFinSum_swap _ q q), natFinSum_swap]
      rfl
    rw [hsw]
    have hz : ∀ z, z < q → planeSliceCard q (fun _ y _ => decide (y < m)) z = q * m := by
      intro z _
      unfold planeSliceCard
      rw [natFinSum_congr q (fun _ _ => natFinSum_lt_indicator m q hm), natFinSum_const]
    rw [natFinSum_congr q hz, natFinSum_const]


/-- Non-vacuity and exact sharpness of `ag3q_parallel_line_ub`: for every `q` and `m <= q`,
    the vertical slab `z < m` satisfies `vertLineCard q A x y <= m` and attains equality
    `cardAG3 q A = q * q * m`. -/
theorem nonvacuity_ag3q_parallel_line_ub (q m : Nat) (hm : m <= q) :
    ∃ A : Nat → Nat → Nat → Bool,
      (∀ x y, x < q → y < q → vertLineCard q A x y <= m) ∧
      cardAG3 q A = q * q * m := by
  refine ⟨fun _ _ z => decide (z < m), ?_, ?_⟩
  · intro x y _ _
    unfold vertLineCard
    rw [natFinSum_lt_indicator m q hm]
    exact Nat.le_refl m
  · unfold cardAG3
    have h1 : ∀ x, x < q →
        natFinSum (fun y => natFinSum (fun z => if decide (z < m) then 1 else 0) q) q = q * m := by
      intro x _
      rw [natFinSum_congr q (fun _ _ => natFinSum_lt_indicator m q hm), natFinSum_const]
    rw [natFinSum_congr q h1, natFinSum_const, Nat.mul_assoc]


/-- Non-vacuity and exact sharpness of `ag3q_cap_pencil_ub` for every `q : Nat`. -/
theorem nonvacuity_ag3q_cap_pencil_ub (q : Nat) :
    ∃ lineOtherCnt : Nat → Nat,
      (∀ l, l < q * q + q + 1 → lineOtherCnt l <= 1) ∧
      1 + natFinSum lineOtherCnt (q * q + q + 1) = q * q + q + 2 := by
  refine ⟨fun _ => 1, fun _ _ => Nat.le_refl 1, ?_⟩
  rw [natFinSum_const, Nat.mul_one]
  omega


/-- Non-vacuity and exact sharpness of `ag3q_bose_plane_pencil_cap_ub` for every `q >= 1`. -/
theorem nonvacuity_ag3q_bose_plane_pencil_cap_ub (q : Nat) (hq : 1 <= q) :
    ∃ planeOtherCnt : Nat → Nat,
      (∀ p, p < q + 1 → planeOtherCnt p <= q - 1) ∧
      2 + natFinSum planeOtherCnt (q + 1) = q * q + 1 := by
  refine ⟨fun _ => q - 1, fun _ _ => Nat.le_refl (q - 1), ?_⟩
  rw [natFinSum_const]
  cases q with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega


/-- Characteristic-2 geometric caveat: on `AG(3, 2) = F_2^3` (where every affine line has
    only 2 points, so no 3 distinct points are collinear), the full indicator
    `A = fun _ _ _ => true` has cardinality `8 > 2^2 + 1 = 5` and every 2D plane slice
    has cardinality `4 = q + 2 > q + 1 = 3`, confirming that the geometric Bose 2D oval
    hypothesis `<= q + 1` in the raw prose requires odd prime powers `q >= 3`. -/
theorem ag3_2_full_cube_exceeds_bose_bound :
    cardAG3 2 (fun _ _ _ => true) = 8 ∧
    2 * 2 + 1 < cardAG3 2 (fun _ _ _ => true) ∧
    (∀ z, z < 2 → planeSliceCard 2 (fun _ _ _ => true) z = 4 ∧ 2 + 1 < planeSliceCard 2 (fun _ _ _ => true) z) := by
  refine ⟨by decide, by decide, ?_⟩
  intro z hz
  have hcase : z = 0 ∨ z = 1 := by omega
  rcases hcase with rfl | rfl <;> decide


/-! ### Part 2: Composite-Torsion Collapse & Exact Machine-Checked `r_4^{proper}((Z/4Z)^2) = 10` (`M18` & `M19`) -/


/-- Universal 2-Torsion Collapse on `Z/(2m)Z`: if `A ⊆ Z/(2m)Z` avoids `(r, r + m)`
    (order-2 step `d = m`), then `|A| <= m` (every 2-torsion coset `{r, r + m}` holds at
    most 1 element of `A`). -/
theorem even_torsion_2ap_coset_collapse (m : Nat) (A : Nat → Bool)
    (hfree : ∀ r, r < m → A r = true → A (r + m) = true → False) :
    natFinSum (fun x => if A x then 1 else 0) (2 * m) <= m := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m, natFinSum_split (fun x => if A x then 1 else 0) m m, ← natFinSum_add]
  have hpt : ∀ r, r < m → (if A r then 1 else 0) + (if A (m + r) then 1 else 0) <= 1 := by
    intro r hr
    cases h1 : A r <;> cases h2 : A (m + r)
    · simp
    · simp
    · simp
    · rw [Nat.add_comm] at h2
      exact absurd h2 (fun h => hfree r hr h1 h)
  have hs := natFinSum_mono m hpt
  rw [natFinSum_const, Nat.mul_one] at hs
  exact hs


/-- Non-vacuity and exact sharpness of `even_torsion_2ap_coset_collapse` for every `m : Nat`:
    the lower half `[0, m)` avoids all pairs `{r, r + m}` and achieves cardinality `m`. -/
theorem nonvacuity_even_torsion_2ap_coset_collapse (m : Nat) :
    ∃ A : Nat → Bool,
      (∀ r, r < m → A r = true → A (r + m) = true → False) ∧
      natFinSum (fun x => if A x then 1 else 0) (2 * m) = m := by
  refine ⟨fun x => decide (x < m), ?_, ?_⟩
  · intro r _ _ h2
    have hlt : r + m < m := of_decide_eq_true h2
    omega
  · exact natFinSum_lt_indicator m (2 * m) (by omega)


/-- Explicit 10-point proper-4-AP-free witness in `(Z/4Z)^2` (bitmask `6119` on `0..15`,
    encoding `(a, b) ∈ (Z/4Z)^2` as `u = 4 * a + b`). -/
def z4SqWitness10 (u : Nat) : Bool := (6119 / 2 ^ u) % 2 == 1


def z4_2Add (u v : Nat) : Nat :=
  4 * ((u / 4 + v / 4) % 4) + (u % 4 + v % 4) % 4


/-- A step `d < 16` in `(Z/4Z)^2` has order 4 (proper 4-AP) iff `(d / 4) % 2 = 1 ∨ (d % 4) % 2 = 1`. -/
def isOrder4Step (d : Nat) : Bool := (d / 4) % 2 == 1 || (d % 4) % 2 == 1


/-- Pure-kernel check that `z4SqWitness10` has exact size `10` and ZERO proper 4-APs in `(Z/4Z)^2`. -/
theorem z4_2_witness10_is_proper_4ap_free :
    natFinSum (fun u => if z4SqWitness10 u then 1 else 0) 16 = 10 ∧
    (∀ x d : Fin 16, isOrder4Step d.val = true →
      z4SqWitness10 x.val = true →
      z4SqWitness10 (z4_2Add x.val d.val) = true →
      z4SqWitness10 (z4_2Add (z4_2Add x.val d.val) d.val) = true →
      z4SqWitness10 (z4_2Add (z4_2Add (z4_2Add x.val d.val) d.val) d.val) = true → False) := by
  constructor <;> decide


/-! ### Strengthening: Exact Equivalence, 2-Torsion Collapse on `(Z/4Z)^2`, and Matching Upper Bound `r_4^{proper}((Z/4Z)^2) = 10` -/


/-- Predicate asserting that `A ⊆ (Z/4Z)^2` contains no proper (order-4) 4-AP. -/
def IsProper4APFreeZ4Sq (A : Nat → Bool) : Prop :=
  ∀ x d : Fin 16, isOrder4Step d.val = true →
    A x.val = true →
    A (z4_2Add x.val d.val) = true →
    A (z4_2Add (z4_2Add x.val d.val) d.val) = true →
    A (z4_2Add (z4_2Add (z4_2Add x.val d.val) d.val) d.val) = true → False


/-- Exact characterization of proper 4-AP steps in `(Z/4Z)^2`: for every `x, d ∈ Fin 16`,
    `isOrder4Step d.val = true` holds iff the 4 terms `x, x + d, x + 2d, x + 3d` in
    `(Z/4Z)^2` are pairwise distinct. -/
theorem z4_2_order4_iff_four_distinct :
    ∀ x d : Fin 16,
      isOrder4Step d.val = true ↔
        let p0 := x.val
        let p1 := z4_2Add p0 d.val
        let p2 := z4_2Add p1 d.val
        let p3 := z4_2Add p2 d.val
        p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 := by
  decide


/-- Direct consequence of `even_torsion_2ap_coset_collapse` on `(Z/4Z)^2`: forbidding the
    single degenerate order-2 step `(2, 0)` (encoded as `d = 8`) collapses cardinality to
    at most `8` (density `<= 1/2`), strictly below the proper-4-AP-free size `10`. -/
theorem z4_2_order2_step8_collapse (A : Nat → Bool)
    (hfree : ∀ x : Fin 16, A x.val = true → A (z4_2Add x.val 8) = true → False) :
    natFinSum (fun u => if A u then 1 else 0) 16 <= 8 := by
  have hpair : ∀ r, r < 8 → A r = true → A (r + 8) = true → False := by
    intro r hr h1 h2
    have hadd : z4_2Add r 8 = r + 8 := by
      unfold z4_2Add
      omega
    rw [← hadd] at h2
    exact hfree ⟨r, by omega⟩ h1 h2
  exact even_torsion_2ap_coset_collapse 8 A hpair


private theorem ind_le_one (b : Bool) : (if b then 1 else 0) <= 1 := by
  cases b <;> decide


private theorem pair_exclusion (A : Nat → Bool) (a b c d : Nat)
    (h : A a = true → A b = true → A c = true → A d = true → False)
    (hab : (if A a then 1 else 0) + (if A b then 1 else 0) = 2) :
    (if A c then 1 else 0) + (if A d then 1 else 0) <= 1 := by
  cases ha : A a
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hab
    have := ind_le_one (A b)
    omega
  · cases hb : A b
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hab
      omega
    · cases hc : A c
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ind_le_one (A d)
      · cases hd : A d
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.le_refl 1
        · exact False.elim (h ha hb hc hd)


private theorem class_pair_exclusion (A : Nat → Bool) (p0 p1 p2 p3 q0 q1 q2 q3 : Nat)
    (h11 : A p0 = true → A p1 = true → A q0 = true → A q1 = true → False)
    (h12 : A p0 = true → A p1 = true → A q2 = true → A q3 = true → False)
    (h21 : A p2 = true → A p3 = true → A q0 = true → A q1 = true → False)
    (h22 : A p2 = true → A p3 = true → A q2 = true → A q3 = true → False) :
    ((if A p0 then 1 else 0) + (if A p1 then 1 else 0) +
     (if A p2 then 1 else 0) + (if A p3 then 1 else 0) >= 3 →
     (if A q0 then 1 else 0) + (if A q1 then 1 else 0) +
     (if A q2 then 1 else 0) + (if A q3 then 1 else 0) <= 2) ∧
    ((if A q0 then 1 else 0) + (if A q1 then 1 else 0) +
     (if A q2 then 1 else 0) + (if A q3 then 1 else 0) >= 3 →
     (if A p0 then 1 else 0) + (if A p1 then 1 else 0) +
     (if A p2 then 1 else 0) + (if A p3 then 1 else 0) <= 2) := by
  have hp0 := ind_le_one (A p0)
  have hp1 := ind_le_one (A p1)
  have hp2 := ind_le_one (A p2)
  have hp3 := ind_le_one (A p3)
  have hq0 := ind_le_one (A q0)
  have hq1 := ind_le_one (A q1)
  have hq2 := ind_le_one (A q2)
  have hq3 := ind_le_one (A q3)
  constructor
  · intro hp
    by_cases hP1 : (if A p0 then 1 else 0) + (if A p1 then 1 else 0) = 2
    · have ht1 := pair_exclusion A p0 p1 q0 q1 h11 hP1
      have ht2 := pair_exclusion A p0 p1 q2 q3 h12 hP1
      omega
    · have hP2 : (if A p2 then 1 else 0) + (if A p3 then 1 else 0) = 2 := by omega
      have ht1 := pair_exclusion A p2 p3 q0 q1 h21 hP2
      have ht2 := pair_exclusion A p2 p3 q2 q3 h22 hP2
      omega
  · intro hq
    by_cases hQ1 : (if A q0 then 1 else 0) + (if A q1 then 1 else 0) = 2
    · have ht1 := pair_exclusion A q0 q1 p0 p1 (fun a b c d => h11 c d a b) hQ1
      have ht2 := pair_exclusion A q0 q1 p2 p3 (fun a b c d => h21 c d a b) hQ1
      omega
    · have hQ2 : (if A q2 then 1 else 0) + (if A q3 then 1 else 0) = 2 := by omega
      have ht1 := pair_exclusion A q2 q3 p0 p1 (fun a b c d => h12 c d a b) hQ2
      have ht2 := pair_exclusion A q2 q3 p2 p3 (fun a b c d => h22 c d a b) hQ2
      omega


private theorem ap4_elim (A : Nat → Bool) (hfree : IsProper4APFreeZ4Sq A)
    (x d a b c e : Nat)
    (hx : x < 16 := by decide) (hd : d < 16 := by decide)
    (hord : isOrder4Step d = true := by decide)
    (h0 : x = a := by decide)
    (h1 : z4_2Add x d = b := by decide)
    (h2 : z4_2Add (z4_2Add x d) d = c := by decide)
    (h3 : z4_2Add (z4_2Add (z4_2Add x d) d) d = e := by decide)
    (ha : A a = true) (hb : A b = true) (hc : A c = true) (he : A e = true) : False := by
  rw [← h0] at ha
  rw [← h1] at hb
  rw [← h2] at hc
  rw [← h3] at he
  exact hfree ⟨x, hx⟩ ⟨d, hd⟩ hord ha hb hc he


private theorem z4_2_parity_constraints (A : Nat → Bool) (hfree : IsProper4APFreeZ4Sq A) :
    let b := fun u => if A u then 1 else 0
    let c00 := b 0 + b 2 + b 8 + b 10
    let c01 := b 1 + b 3 + b 9 + b 11
    let c10 := b 4 + b 6 + b 12 + b 14
    let c11 := b 5 + b 7 + b 13 + b 15
    natFinSum b 16 = c00 + c01 + c10 + c11 ∧
    c00 <= 4 ∧ c01 <= 4 ∧ c10 <= 4 ∧ c11 <= 4 ∧
    (c00 >= 3 → c01 <= 2) ∧ (c01 >= 3 → c00 <= 2) ∧
    (c00 >= 3 → c10 <= 2) ∧ (c10 >= 3 → c00 <= 2) ∧
    (c00 >= 3 → c11 <= 2) ∧ (c11 >= 3 → c00 <= 2) ∧
    (c01 >= 3 → c10 <= 2) ∧ (c10 >= 3 → c01 <= 2) ∧
    (c01 >= 3 → c11 <= 2) ∧ (c11 >= 3 → c01 <= 2) ∧
    (c10 >= 3 → c11 <= 2) ∧ (c11 >= 3 → c10 <= 2) := by
  intro b c00 c01 c10 c11
  have hsum : natFinSum b 16 = c00 + c01 + c10 + c11 := by
    simp only [natFinSum, c00, c01, c10, c11]
    omega
  have hb : ∀ u, b u <= 1 := fun u => ind_le_one (A u)
  have h00_le : c00 <= 4 := by
    have := hb 0; have := hb 2; have := hb 8; have := hb 10
    omega
  have h01_le : c01 <= 4 := by
    have := hb 1; have := hb 3; have := hb 9; have := hb 11
    omega
  have h10_le : c10 <= 4 := by
    have := hb 4; have := hb 6; have := hb 12; have := hb 14
    omega
  have h11_le : c11 <= 4 := by
    have := hb 5; have := hb 7; have := hb 13; have := hb 15
    omega
  -- Pair (C00, C01): {0,2},{8,10} x {1,3},{9,11}
  have h_00_01 := class_pair_exclusion A 0 2 8 10 1 3 9 11
    (fun h0 h2 h1 h3 => ap4_elim A hfree 0 1 0 1 2 3 (ha := h0) (hb := h1) (hc := h2) (he := h3))
    (fun h0 h2 h9 h11 => ap4_elim A hfree 0 9 0 9 2 11 (ha := h0) (hb := h9) (hc := h2) (he := h11))
    (fun h8 h10 h1 h3 => ap4_elim A hfree 1 9 1 10 3 8 (ha := h1) (hb := h10) (hc := h3) (he := h8))
    (fun h8 h10 h9 h11 => ap4_elim A hfree 8 1 8 9 10 11 (ha := h8) (hb := h9) (hc := h10) (he := h11))
  -- Pair (C00, C10): {0,8},{2,10} x {4,12},{6,14}
  have h_00_10_raw := class_pair_exclusion A 0 8 2 10 4 12 6 14
    (fun h0 h8 h4 h12 => ap4_elim A hfree 0 4 0 4 8 12 (ha := h0) (hb := h4) (hc := h8) (he := h12))
    (fun h0 h8 h6 h14 => ap4_elim A hfree 0 6 0 6 8 14 (ha := h0) (hb := h6) (hc := h8) (he := h14))
    (fun h2 h10 h4 h12 => ap4_elim A hfree 2 6 2 4 10 12 (ha := h2) (hb := h4) (hc := h10) (he := h12))
    (fun h2 h10 h6 h14 => ap4_elim A hfree 2 4 2 6 10 14 (ha := h2) (hb := h6) (hc := h10) (he := h14))
  -- Pair (C00, C11): {0,10},{2,8} x {5,15},{7,13}
  have h_00_11_raw := class_pair_exclusion A 0 10 2 8 5 15 7 13
    (fun h0 h10 h5 h15 => ap4_elim A hfree 0 5 0 5 10 15 (ha := h0) (hb := h5) (hc := h10) (he := h15))
    (fun h0 h10 h7 h13 => ap4_elim A hfree 0 7 0 7 10 13 (ha := h0) (hb := h7) (hc := h10) (he := h13))
    (fun h2 h8 h5 h15 => ap4_elim A hfree 2 7 2 5 8 15 (ha := h2) (hb := h5) (hc := h8) (he := h15))
    (fun h2 h8 h7 h13 => ap4_elim A hfree 2 5 2 7 8 13 (ha := h2) (hb := h7) (hc := h8) (he := h13))
  -- Pair (C01, C10): {1,11},{3,9} x {4,14},{6,12}
  have h_01_10_raw := class_pair_exclusion A 1 11 3 9 4 14 6 12
    (fun h1 h11 h4 h14 => ap4_elim A hfree 1 7 1 4 11 14 (ha := h1) (hb := h4) (hc := h11) (he := h14))
    (fun h1 h11 h6 h12 => ap4_elim A hfree 1 5 1 6 11 12 (ha := h1) (hb := h6) (hc := h11) (he := h12))
    (fun h3 h9 h4 h14 => ap4_elim A hfree 3 5 3 4 9 14 (ha := h3) (hb := h4) (hc := h9) (he := h14))
    (fun h3 h9 h6 h12 => ap4_elim A hfree 3 7 3 6 9 12 (ha := h3) (hb := h6) (hc := h9) (he := h12))
  -- Pair (C01, C11): {1,9},{3,11} x {5,13},{7,15}
  have h_01_11_raw := class_pair_exclusion A 1 9 3 11 5 13 7 15
    (fun h1 h9 h5 h13 => ap4_elim A hfree 1 4 1 5 9 13 (ha := h1) (hb := h5) (hc := h9) (he := h13))
    (fun h1 h9 h7 h15 => ap4_elim A hfree 1 6 1 7 9 15 (ha := h1) (hb := h7) (hc := h9) (he := h15))
    (fun h3 h11 h5 h13 => ap4_elim A hfree 3 6 3 5 11 13 (ha := h3) (hb := h5) (hc := h11) (he := h13))
    (fun h3 h11 h7 h15 => ap4_elim A hfree 3 4 3 7 11 15 (ha := h3) (hb := h7) (hc := h11) (he := h15))
  -- Pair (C10, C11): {4,6},{12,14} x {5,7},{13,15}
  have h_10_11 := class_pair_exclusion A 4 6 12 14 5 7 13 15
    (fun h4 h6 h5 h7 => ap4_elim A hfree 4 1 4 5 6 7 (ha := h4) (hb := h5) (hc := h6) (he := h7))
    (fun h4 h6 h13 h15 => ap4_elim A hfree 4 9 4 13 6 15 (ha := h4) (hb := h13) (hc := h6) (he := h15))
    (fun h12 h14 h5 h7 => ap4_elim A hfree 5 9 5 14 7 12 (ha := h5) (hb := h14) (hc := h7) (he := h12))
    (fun h12 h14 h13 h15 => ap4_elim A hfree 12 1 12 13 14 15 (ha := h12) (hb := h13) (hc := h14) (he := h15))
  refine ⟨hsum, h00_le, h01_le, h10_le, h11_le,
    h_00_01.1, h_00_01.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h_10_11.1, h_10_11.2⟩
  · intro h
    dsimp only [c00, c10, b] at h ⊢
    have := h_00_10_raw.1 (by omega)
    omega
  · intro h
    dsimp only [c00, c10, b] at h ⊢
    have := h_00_10_raw.2 (by omega)
    omega
  · intro h
    dsimp only [c00, c11, b] at h ⊢
    have := h_00_11_raw.1 (by omega)
    omega
  · intro h
    dsimp only [c00, c11, b] at h ⊢
    have := h_00_11_raw.2 (by omega)
    omega
  · intro h
    dsimp only [c01, c10, b] at h ⊢
    have := h_01_10_raw.1 (by omega)
    omega
  · intro h
    dsimp only [c01, c10, b] at h ⊢
    have := h_01_10_raw.2 (by omega)
    omega
  · intro h
    dsimp only [c01, c11, b] at h ⊢
    have := h_01_11_raw.1 (by omega)
    omega
  · intro h
    dsimp only [c01, c11, b] at h ⊢
    have := h_01_11_raw.2 (by omega)
    omega


private theorem four_class_sum_bound (c00 c01 c10 c11 : Nat)
    (h00 : c00 <= 4) (h01 : c01 <= 4) (h10 : c10 <= 4) (h11 : c11 <= 4)
    (h00_01 : c00 >= 3 → c01 <= 2) (h01_00 : c01 >= 3 → c00 <= 2)
    (h00_10 : c00 >= 3 → c10 <= 2) (h10_00 : c10 >= 3 → c00 <= 2)
    (h00_11 : c00 >= 3 → c11 <= 2) (h11_00 : c11 >= 3 → c00 <= 2)
    (h01_10 : c01 >= 3 → c10 <= 2) (h10_01 : c10 >= 3 → c01 <= 2)
    (h01_11 : c01 >= 3 → c11 <= 2) (h11_01 : c11 >= 3 → c01 <= 2)
    (h10_11 : c10 >= 3 → c11 <= 2) (h11_10 : c11 >= 3 → c10 <= 2) :
    c00 + c01 + c10 + c11 <= 10 ∧
    (c00 + c01 + c10 + c11 = 10 →
      (c00 = 4 ∧ c01 = 2 ∧ c10 = 2 ∧ c11 = 2) ∨
      (c00 = 2 ∧ c01 = 4 ∧ c10 = 2 ∧ c11 = 2) ∨
      (c00 = 2 ∧ c01 = 2 ∧ c10 = 4 ∧ c11 = 2) ∨
      (c00 = 2 ∧ c01 = 2 ∧ c10 = 2 ∧ c11 = 4)) := by
  by_cases hc00 : c00 >= 3
  · have a1 := h00_01 hc00
    have a2 := h00_10 hc00
    have a3 := h00_11 hc00
    exact ⟨by omega, fun heq => Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
  · by_cases hc01 : c01 >= 3
    · have a1 := h01_00 hc01
      have a2 := h01_10 hc01
      have a3 := h01_11 hc01
      exact ⟨by omega, fun heq => Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
    · by_cases hc10 : c10 >= 3
      · have a1 := h10_00 hc10
        have a2 := h10_01 hc10
        have a3 := h10_11 hc10
        exact ⟨by omega, fun heq => Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))⟩
      · by_cases hc11 : c11 >= 3
        · have a1 := h11_00 hc11
          have a2 := h11_01 hc11
          have a3 := h11_10 hc11
          exact ⟨by omega, fun heq => Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))⟩
        · exact ⟨by omega, fun heq => by omega⟩


/-- **MATCHING UPPER BOUND (`r_4^{proper}((Z/4Z)^2) <= 10`)**:
    Every proper-4-AP-free subset `A ⊆ (Z/4Z)^2` has cardinality at most `10`.
    Proved structurally without brute-force enumeration via the 4 parity classes
    (cosets of `2 * (Z/4Z)^2`): if any class has size `>= 3`, each of the 3 other classes
    must have size `<= 2`, yielding `<= 4 + 2 + 2 + 2 = 10` (and otherwise `<= 8`). -/
theorem z4_2_proper_4ap_free_ub (A : Nat → Bool) (hfree : IsProper4APFreeZ4Sq A) :
    natFinSum (fun u => if A u then 1 else 0) 16 <= 10 := by
  have ⟨hsum, h00, h01, h10, h11,
        h00_01, h01_00, h00_10, h10_00, h00_11, h11_00,
        h01_10, h10_01, h01_11, h11_01, h10_11, h11_10⟩ := z4_2_parity_constraints A hfree
  have hbd := (four_class_sum_bound _ _ _ _ h00 h01 h10 h11
        h00_01 h01_00 h00_10 h10_00 h00_11 h11_00
        h01_10 h10_01 h01_11 h11_01 h10_11 h11_10).1
  rw [hsum]
  exact hbd


/-- **EXTREMAL STRUCTURE THEOREM FOR `(Z/4Z)^2`**:
    Every maximum proper-4-AP-free subset `A ⊆ (Z/4Z)^2` of size `10` must contain one full
    parity class of size `4` and exactly `2` elements in each of the other three parity
    classes (profile `(4, 2, 2, 2)`). -/
theorem z4_2_proper_4ap_free_max_profile (A : Nat → Bool) (hfree : IsProper4APFreeZ4Sq A)
    (hcard : natFinSum (fun u => if A u then 1 else 0) 16 = 10) :
    let b := fun u => if A u then 1 else 0
    let c00 := b 0 + b 2 + b 8 + b 10
    let c01 := b 1 + b 3 + b 9 + b 11
    let c10 := b 4 + b 6 + b 12 + b 14
    let c11 := b 5 + b 7 + b 13 + b 15
    (c00 = 4 ∧ c01 = 2 ∧ c10 = 2 ∧ c11 = 2) ∨
    (c00 = 2 ∧ c01 = 4 ∧ c10 = 2 ∧ c11 = 2) ∨
    (c00 = 2 ∧ c01 = 2 ∧ c10 = 4 ∧ c11 = 2) ∨
    (c00 = 2 ∧ c01 = 2 ∧ c10 = 2 ∧ c11 = 4) := by
  have ⟨hsum, h00, h01, h10, h11,
        h00_01, h01_00, h00_10, h10_00, h00_11, h11_00,
        h01_10, h10_01, h01_11, h11_01, h10_11, h11_10⟩ := z4_2_parity_constraints A hfree
  have hprof := (four_class_sum_bound _ _ _ _ h00 h01 h10 h11
        h00_01 h01_00 h00_10 h10_00 h00_11 h11_00
        h01_10 h10_01 h01_11 h11_01 h10_11 h11_10).2
  rw [hsum] at hcard
  exact hprof hcard


/-- **EXACT EXTREMAL THEOREM (`r_4^{proper}((Z/4Z)^2) = 10`)**:
    Combines the explicit 10-point witness `z4SqWitness10` and the universal upper bound
    `z4_2_proper_4ap_free_ub` to establish `r_4^{proper}((Z/4Z)^2) = 10` in both directions. -/
theorem z4_2_r4_proper_eq_10 :
    (∃ A : Nat → Bool,
      natFinSum (fun u => if A u then 1 else 0) 16 = 10 ∧
      IsProper4APFreeZ4Sq A) ∧
    (∀ A : Nat → Bool,
      IsProper4APFreeZ4Sq A →
      natFinSum (fun u => if A u then 1 else 0) 16 <= 10) :=
  ⟨⟨z4SqWitness10, z4_2_witness10_is_proper_4ap_free⟩, z4_2_proper_4ap_free_ub⟩


end Erdos142.M17M18CompositeAG3q
