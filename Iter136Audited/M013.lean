set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M013 — Exact 22-Element 5-AP-Free Witness in `F_7^2`

- **Original atlas filename:** `F7_2_Exact22Witness.lean`
- **Namespace:** `Erdos142.F7TwoWitness`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `EXPANDED_FROM_GENERATOR_AND_VERIFIED` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `C_BoundedOrFinite`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction & template expansion:** The unedited draft extract
failed Lean 4.36.0 Core compilation because `witness22List` contained an
unexpanded Python f-string placeholder `{wit_ids}` (and two docstrings retained
escaped Python f-string braces `{{...}}`). In this audited module, `{wit_ids}`
has been expanded to the independently verified 22-element witness list
`[0, 1, 3, 5, 7, 8, 9, 14, 17, 19, 20, 23, 29, 30, 31, 32, 36, 37, 39, 40, 42, 45]`
encoding points `(x, y) ∈ F_7^2` as `x + 7 * y ∈ {0..48}`. Once expanded, all
three original theorems (`witness22_card`, `witness22_all_lines_le_4`, and
`witness22_5ap_free`) hold verbatim with zero weakening in standalone zero-import
Lean 4.36.0 Core.

**Exact formal boundary:** This module machine-checks:
1. All three original finite-witness theorems verbatim: exact cardinality `22`
   (`witness22_card`), the Boolean line-density check `allLinesLe4 = true`
   (`witness22_all_lines_le_4`), and the direct 5-AP-freeness check
   `noNontrivial5AP = true` (`witness22_5ap_free`).
2. List integrity and coordinate-encoding injectivity (`witness22List_length`,
   `witness22List_sorted`, `witness22List_lt_49`, `ptIdx_inj`), together with
   Prop-level universal reflections over all `Nat` coordinates in `F_7^2`
   (`witness22_lineHits_le_4`, `witness22_no_nontrivial_5ap`) and sharpness of
   the 4-points-per-line bound (`witness22_attains_4_on_line`).
3. The universal structural equivalence in `F_7^2`: for EVERY subset
   `A : Nat → Bool`, `A` is 5-AP-free if and only if every affine line in
   `F_7^2` meets `A` in at most `4` points (`f72_5ap_free_iff_all_lines_le_4`).
4. Inclusion-maximality (completeness as a `(22, 4)`-arc): every point of
   `F_7^2` outside `witness22` lies on a 4-secant (`witness22_is_complete_arc`,
   `witness22_inclusion_maximal`), so no strict superset of `witness22` in
   `F_7^2` is 5-AP-free (`witness22_not_extendable_5ap_free`).

**What is NOT proved here:** Although the original raw docstring referred to
this witness as "optimal" (and in finite geometry it is known externally that
`m_4(2, 7) = 22`), this Lean module proves only the lower-bound witness
`|witness22| = 22` and its inclusion-maximality; it does **not** formally prove
the global upper bound `|A| <= 22` over all 5-AP-free subsets `A ⊆ F_7^2`, nor
any higher-dimensional bound in `F_7^d`, nor Erdős Problem #142.
-/

namespace Erdos142.F7TwoWitness

/-! ### Original Witness Definitions & Verbatim Theorems (Expanded from `{wit_ids}`) -/

/-- Exact 22-element 5-AP-free set in `F_7^2` encoded as `x + 7 * y ∈ {0..48}`
    (expanded from the raw generator placeholder `{wit_ids}`). -/
def witness22List : List Nat :=
  [0, 1, 3, 5, 7, 8, 9, 14, 17, 19, 20, 23, 29, 30, 31, 32, 36, 37, 39, 40, 42, 45]

def inWitness22 (i : Nat) : Bool :=
  witness22List.contains i

def ptIdx (x y : Nat) : Nat := (x % 7) + 7 * (y % 7)

def setCard49 (A : Nat → Bool) : Nat :=
  (List.range 49).foldl (fun acc i => acc + if A i then 1 else 0) 0

/-- Exact cardinality = 22. -/
theorem witness22_card : setCard49 inWitness22 = 22 := by
  decide

/-- Count of points of `witness22` on the affine line `{(x0 + t*dx, y0 + t*dy) mod 7 : t < 7}`. -/
def lineHits (x0 y0 dx dy : Nat) : Nat :=
  (List.range 7).foldl (fun acc t =>
    acc + if inWitness22 (ptIdx (x0 + t * dx) (y0 + t * dy)) then 1 else 0) 0

/-- Check all 56 affine lines (8 canonical directions across all basepoints) have `<= 4` hits. -/
def allLinesLe4 : Bool :=
  let dirs := [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]
  dirs.all (fun (dx, dy) =>
    (List.range 7).all (fun x0 =>
      (List.range 7).all (fun y0 =>
        decide (lineHits x0 y0 dx dy <= 4))))

theorem witness22_all_lines_le_4 : allLinesLe4 = true := by
  decide

/-- Direct 5-AP-freeness check across ALL 49 basepoints and ALL 48 nonzero steps `(dx, dy)` in `F_7^2`. -/
def noNontrivial5AP : Bool :=
  (List.range 7).all (fun x0 =>
    (List.range 7).all (fun y0 =>
      (List.range 7).all (fun dx =>
        (List.range 7).all (fun dy =>
          if dx == 0 && dy == 0 then true
          else !(List.range 5).all (fun t =>
            inWitness22 (ptIdx (x0 + t * dx) (y0 + t * dy)))))))

theorem witness22_5ap_free : noNontrivial5AP = true := by
  decide

/-! ### List Integrity & Coordinate-Encoding Sanity -/

/-- The expanded witness list has length 22. -/
theorem witness22List_length : witness22List.length = 22 := by
  decide

/-- The expanded witness list is strictly increasing (hence duplicate-free). -/
theorem witness22List_sorted : witness22List.Pairwise (· < ·) := by
  decide

/-- Every element of `witness22List` lies in `{0..48}`. -/
theorem witness22List_lt_49 : ∀ i ∈ witness22List, i < 49 := by
  decide

/-- Coordinate index `ptIdx x y` always lies in `{0..48}`. -/
theorem ptIdx_lt (x y : Nat) : ptIdx x y < 49 := by
  unfold ptIdx
  omega

/-- `ptIdx` depends only on coordinates modulo 7. -/
theorem ptIdx_mod (x y : Nat) : ptIdx (x % 7) (y % 7) = ptIdx x y := by
  unfold ptIdx
  simp

/-- `ptIdx` is injective on `{0..6} × {0..6}`. -/
theorem ptIdx_inj {x1 y1 x2 y2 : Nat}
    (hx1 : x1 < 7) (hy1 : y1 < 7) (hx2 : x2 < 7) (hy2 : y2 < 7)
    (heq : ptIdx x1 y1 = ptIdx x2 y2) : x1 = x2 ∧ y1 = y2 := by
  unfold ptIdx at heq
  rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1,
      Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at heq
  omega

/-- Every index `i < 49` is represented by `(i % 7, i / 7)`. -/
theorem ptIdx_div_mod {i : Nat} (hi : i < 49) : ptIdx (i % 7) (i / 7) = i := by
  unfold ptIdx
  have h1 : i % 7 < 7 := Nat.mod_lt i (by decide)
  have h2 : i / 7 < 7 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

/-- Step evaluation `ptIdx (x0 + t * dx) (y0 + t * dy)` depends only on arguments modulo 7. -/
private theorem ptIdx_step_mod (x0 y0 dx dy t : Nat) :
    ptIdx (x0 + t * dx) (y0 + t * dy) =
      ptIdx (x0 % 7 + t * (dx % 7)) (y0 % 7 + t * (dy % 7)) := by
  unfold ptIdx
  have hx : (x0 + t * dx) % 7 = (x0 % 7 + t * (dx % 7)) % 7 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hy : (y0 + t * dy) % 7 = (y0 % 7 + t * (dy % 7)) % 7 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hx, hy]

/-! ### Universal `F_7^2` Equivalence: 5-AP-Free ↔ Every Affine Line Has `<= 4` Hits -/

/-- General line-hit count for an arbitrary subset `A : Nat → Bool` of `F_7^2`. -/
def lineHitsOf (A : Nat → Bool) (x0 y0 dx dy : Nat) : Nat :=
  (List.range 7).foldl (fun acc t =>
    acc + if A (ptIdx (x0 + t * dx) (y0 + t * dy)) then 1 else 0) 0

/-- Prop-level 5-AP-freeness on `F_7^2` for an arbitrary subset `A : Nat → Bool`. -/
def Is5APFreeF72 (A : Nat → Bool) : Prop :=
  ∀ x0 y0 dx dy : Nat, ¬ (dx % 7 = 0 ∧ dy % 7 = 0) →
    ¬ (∀ t : Nat, t < 5 → A (ptIdx (x0 + t * dx) (y0 + t * dy)) = true)

/-- Prop-level `<= 4` hits on every affine line of `F_7^2` for an arbitrary subset `A : Nat → Bool`. -/
def AllLinesLe4F72 (A : Nat → Bool) : Prop :=
  ∀ x0 y0 dx dy : Nat, ¬ (dx % 7 = 0 ∧ dy % 7 = 0) →
    lineHitsOf A x0 y0 dx dy ≤ 4

private theorem foldl_range7_eq (f : Nat → Bool) :
    (List.range 7).foldl (fun acc t => acc + if f t then 1 else 0) 0 =
      (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
      (if f 3 then 1 else 0) + (if f 4 then 1 else 0) + (if f 5 then 1 else 0) +
      (if f 6 then 1 else 0) := by
  have hr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [hr]
  simp only [List.foldl, Nat.zero_add]

private theorem mod7_mul_nonzero {s a : Nat} (hs : s % 7 ≠ 0) (ha : a % 7 ≠ 0) :
    (s * a) % 7 ≠ 0 := by
  rw [Nat.mul_mod]
  have hs7 : s % 7 < 7 := Nat.mod_lt s (by decide)
  have ha7 : a % 7 < 7 := Nat.mod_lt a (by decide)
  have hchk : ∀ u : Fin 7, ∀ v : Fin 7, u.val ≠ 0 → v.val ≠ 0 → (u.val * v.val) % 7 ≠ 0 := by
    decide
  exact hchk ⟨s % 7, hs7⟩ ⟨a % 7, ha7⟩ hs ha

private def bitOf7 (m t : Nat) : Bool :=
  (m / (2 ^ (t % 7))) % 2 == 1

private theorem bitOf7_5_hits_has_5ap :
    ∀ m : Fin 128,
      5 ≤ (List.range 7).foldl (fun acc t => acc + if bitOf7 m.val t then 1 else 0) 0 →
      ∃ a : Fin 7, ∃ s : Fin 7, s.val ≠ 0 ∧
        ∀ t : Fin 5, bitOf7 m.val (a.val + t.val * s.val) = true := by
  decide

private theorem f7_line_5_hits_has_5ap (P : Nat → Bool)
    (hper : ∀ t : Nat, P (t % 7) = P t)
    (h5 : 5 ≤ (List.range 7).foldl (fun acc t => acc + if P t then 1 else 0) 0) :
    ∃ a s : Nat, s % 7 ≠ 0 ∧ ∀ t : Nat, t < 5 → P (a + t * s) = true := by
  let c0 : Nat := if P 0 then 1 else 0
  let c1 : Nat := if P 1 then 1 else 0
  let c2 : Nat := if P 2 then 1 else 0
  let c3 : Nat := if P 3 then 1 else 0
  let c4 : Nat := if P 4 then 1 else 0
  let c5 : Nat := if P 5 then 1 else 0
  let c6 : Nat := if P 6 then 1 else 0
  have hc0 : c0 ≤ 1 := by simp only [c0]; split <;> omega
  have hc1 : c1 ≤ 1 := by simp only [c1]; split <;> omega
  have hc2 : c2 ≤ 1 := by simp only [c2]; split <;> omega
  have hc3 : c3 ≤ 1 := by simp only [c3]; split <;> omega
  have hc4 : c4 ≤ 1 := by simp only [c4]; split <;> omega
  have hc5 : c5 ≤ 1 := by simp only [c5]; split <;> omega
  have hc6 : c6 ≤ 1 := by simp only [c6]; split <;> omega
  let m : Nat := c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6
  have hm_lt : m < 128 := by omega
  have hbit_eq : ∀ t : Nat, bitOf7 m t = P t := by
    intro t
    rw [← hper t]
    have ht : t % 7 < 7 := Nat.mod_lt t (by decide)
    unfold bitOf7
    match htm : t % 7 with
    | 0 =>
      have hd : (m / 2 ^ 0) % 2 = c0 := by omega
      rw [hd]
      simp only [c0]
      cases P 0 <;> rfl
    | 1 =>
      have hd : (m / 2 ^ 1) % 2 = c1 := by omega
      rw [hd]
      simp only [c1]
      cases P 1 <;> rfl
    | 2 =>
      have hd : (m / 2 ^ 2) % 2 = c2 := by omega
      rw [hd]
      simp only [c2]
      cases P 2 <;> rfl
    | 3 =>
      have hd : (m / 2 ^ 3) % 2 = c3 := by omega
      rw [hd]
      simp only [c3]
      cases P 3 <;> rfl
    | 4 =>
      have hd : (m / 2 ^ 4) % 2 = c4 := by omega
      rw [hd]
      simp only [c4]
      cases P 4 <;> rfl
    | 5 =>
      have hd : (m / 2 ^ 5) % 2 = c5 := by omega
      rw [hd]
      simp only [c5]
      cases P 5 <;> rfl
    | 6 =>
      have hd : (m / 2 ^ 6) % 2 = c6 := by omega
      rw [hd]
      simp only [c6]
      cases P 6 <;> rfl
    | k + 7 => omega
  have h5m : 5 ≤ (List.range 7).foldl (fun acc t => acc + if bitOf7 m t then 1 else 0) 0 := by
    rw [foldl_range7_eq] at h5 ⊢
    simpa only [hbit_eq] using h5
  obtain ⟨a, s, hsne, htap⟩ := bitOf7_5_hits_has_5ap ⟨m, hm_lt⟩ h5m
  refine ⟨a.val, s.val, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt s.isLt]
    exact hsne
  · intro t ht
    have h1 := htap ⟨t, ht⟩
    rw [hbit_eq] at h1
    exact h1

/-- Universal structural equivalence in `F_7^2`: a subset `A ⊆ F_7^2` is 5-AP-free
    if and only if every affine line in `F_7^2` contains at most `4` points of `A`. -/
theorem f72_5ap_free_iff_all_lines_le_4 (A : Nat → Bool) :
    Is5APFreeF72 A ↔ AllLinesLe4F72 A := by
  constructor
  · intro hfree x0 y0 dx dy hnd
    by_cases hle : lineHitsOf A x0 y0 dx dy ≤ 4
    · exact hle
    · exfalso
      have h5 : 5 ≤ lineHitsOf A x0 y0 dx dy := by omega
      let P : Nat → Bool := fun t => A (ptIdx (x0 + t * dx) (y0 + t * dy))
      have hper : ∀ t : Nat, P (t % 7) = P t := by
        intro t
        simp only [P, ptIdx]
        have hx : (x0 + t % 7 * dx) % 7 = (x0 + t * dx) % 7 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hy : (y0 + t % 7 * dy) % 7 = (y0 + t * dy) % 7 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hx, hy]
      obtain ⟨a, s, hsne, htap⟩ := f7_line_5_hits_has_5ap P hper h5
      have hnd' : ¬ ((s * dx) % 7 = 0 ∧ (s * dy) % 7 = 0) := by
        intro ⟨h1, h2⟩
        apply hnd
        constructor
        · by_cases hdx : dx % 7 = 0
          · exact hdx
          · exact absurd h1 (mod7_mul_nonzero hsne hdx)
        · by_cases hdy : dy % 7 = 0
          · exact hdy
          · exact absurd h2 (mod7_mul_nonzero hsne hdy)
      apply hfree (x0 + a * dx) (y0 + a * dy) (s * dx) (s * dy) hnd'
      intro t ht
      have hpt := htap t ht
      have hidx : ptIdx (x0 + a * dx + t * (s * dx)) (y0 + a * dy + t * (s * dy)) =
                  ptIdx (x0 + (a + t * s) * dx) (y0 + (a + t * s) * dy) := by
        have hx : x0 + a * dx + t * (s * dx) = x0 + (a + t * s) * dx := by grind
        have hy : y0 + a * dy + t * (s * dy) = y0 + (a + t * s) * dy := by grind
        rw [hx, hy]
      rw [hidx]
      exact hpt
  · intro hlines x0 y0 dx dy hnd h5ap
    have hle := hlines x0 y0 dx dy hnd
    unfold lineHitsOf at hle
    rw [foldl_range7_eq] at hle
    have h0 : A (ptIdx (x0 + 0 * dx) (y0 + 0 * dy)) = true := h5ap 0 (by decide)
    have h1 : A (ptIdx (x0 + 1 * dx) (y0 + 1 * dy)) = true := h5ap 1 (by decide)
    have h2 : A (ptIdx (x0 + 2 * dx) (y0 + 2 * dy)) = true := h5ap 2 (by decide)
    have h3 : A (ptIdx (x0 + 3 * dx) (y0 + 3 * dy)) = true := h5ap 3 (by decide)
    have h4 : A (ptIdx (x0 + 4 * dx) (y0 + 4 * dy)) = true := h5ap 4 (by decide)
    simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hle
    omega

/-! ### Prop-Level Universal Soundness Bridges for `witness22` -/

/-- Prop-level reflection of `witness22_5ap_free`: `witness22` has no nontrivial 5-AP
    for ANY basepoint `(x0, y0)` and ANY nonzero step `(dx, dy) mod 7 ≠ (0, 0)`. -/
theorem witness22_no_nontrivial_5ap : Is5APFreeF72 inWitness22 := by
  intro x0 y0 dx dy hnd h5ap
  have hraw := witness22_5ap_free
  unfold noNontrivial5AP at hraw
  rw [List.all_eq_true] at hraw
  have hx0 := hraw (x0 % 7) (List.mem_range.mpr (Nat.mod_lt x0 (by decide)))
  rw [List.all_eq_true] at hx0
  have hy0 := hx0 (y0 % 7) (List.mem_range.mpr (Nat.mod_lt y0 (by decide)))
  rw [List.all_eq_true] at hy0
  have hdx := hy0 (dx % 7) (List.mem_range.mpr (Nat.mod_lt dx (by decide)))
  rw [List.all_eq_true] at hdx
  have hdy := hdx (dy % 7) (List.mem_range.mpr (Nat.mod_lt dy (by decide)))
  have hcond : (dx % 7 == 0 && dy % 7 == 0) = false := by
    cases h1 : (dx % 7 == 0) <;> cases h2 : (dy % 7 == 0)
    · rfl
    · rfl
    · rfl
    · exfalso
      exact hnd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
  rw [hcond] at hdy
  have hnotall : ((List.range 5).all (fun t =>
      inWitness22 (ptIdx (x0 % 7 + t * (dx % 7)) (y0 % 7 + t * (dy % 7))))) = false := by
    simpa using hdy
  have hall : ((List.range 5).all (fun t =>
      inWitness22 (ptIdx (x0 % 7 + t * (dx % 7)) (y0 % 7 + t * (dy % 7))))) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    rw [← ptIdx_step_mod]
    exact h5ap t ht
  rw [hall] at hnotall
  exact Bool.noConfusion hnotall

/-- Every affine line in `F_7^2` (for ANY `x0 y0 dx dy : Nat` with `(dx, dy) mod 7 ≠ (0, 0)`)
    meets `witness22` in at most `4` points. -/
theorem witness22_lineHits_le_4 :
    ∀ x0 y0 dx dy : Nat, ¬ (dx % 7 = 0 ∧ dy % 7 = 0) →
      lineHits x0 y0 dx dy ≤ 4 := by
  have h := (f72_5ap_free_iff_all_lines_le_4 inWitness22).mp witness22_no_nontrivial_5ap
  exact h

/-- Sharpness: the horizontal line `y = 0` contains exactly `4` points of `witness22`
    (`(0,0), (1,0), (3,0), (5,0)`), confirming `witness22` is a `(22, 4)`-arc. -/
theorem witness22_attains_4_on_line : lineHits 0 0 1 0 = 4 := by
  decide

/-! ### Completeness (Inclusion-Maximality) of `witness22` in `F_7^2` -/

/-- Every point of `F_7^2` outside `witness22` lies on at least one 4-secant line. -/
def allOutsideOn4Secant : Bool :=
  let dirs := [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]
  (List.range 7).all (fun x =>
    (List.range 7).all (fun y =>
      if inWitness22 (ptIdx x y) then true
      else dirs.any (fun (dx, dy) => decide (lineHits x y dx dy = 4))))

theorem witness22_is_complete_arc : allOutsideOn4Secant = true := by
  decide

private theorem lineHits_mod (x0 y0 dx dy : Nat) :
    lineHits x0 y0 dx dy = lineHits (x0 % 7) (y0 % 7) (dx % 7) (dy % 7) := by
  unfold lineHits
  rw [foldl_range7_eq, foldl_range7_eq]
  rw [ptIdx_step_mod x0 y0 dx dy 0, ptIdx_step_mod x0 y0 dx dy 1,
      ptIdx_step_mod x0 y0 dx dy 2, ptIdx_step_mod x0 y0 dx dy 3,
      ptIdx_step_mod x0 y0 dx dy 4, ptIdx_step_mod x0 y0 dx dy 5,
      ptIdx_step_mod x0 y0 dx dy 6]

/-- Prop-level completeness: every point `(x, y) ∈ F_7^2` outside `witness22` lies on an
    affine line already containing `4` points of `witness22`. -/
theorem witness22_inclusion_maximal (x y : Nat)
    (hnot : inWitness22 (ptIdx x y) = false) :
    ∃ dx dy : Nat, ¬ (dx % 7 = 0 ∧ dy % 7 = 0) ∧ lineHits x y dx dy = 4 := by
  have hraw := witness22_is_complete_arc
  unfold allOutsideOn4Secant at hraw
  rw [List.all_eq_true] at hraw
  have hx := hraw (x % 7) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
  rw [List.all_eq_true] at hx
  have hy := hx (y % 7) (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  rw [ptIdx_mod, hnot] at hy
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hy
  obtain ⟨⟨dx, dy⟩, hmem, hhit⟩ := hy
  have hhit4 : lineHits (x % 7) (y % 7) dx dy = 4 := of_decide_eq_true hhit
  have hdir_nz : ¬ (dx % 7 = 0 ∧ dy % 7 = 0) ∧ dx % 7 = dx ∧ dy % 7 = dy := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> cases h <;> decide
  refine ⟨dx, dy, hdir_nz.1, ?_⟩
  rw [lineHits_mod, hdir_nz.2.1, hdir_nz.2.2]
  exact hhit4

/-- No strict superset of `witness22` inside `F_7^2` can remain 5-AP-free. -/
theorem witness22_not_extendable_5ap_free (A : Nat → Bool)
    (hsub : ∀ i : Nat, i < 49 → inWitness22 i = true → A i = true)
    (hstrict : ∃ i : Nat, i < 49 ∧ inWitness22 i = false ∧ A i = true) :
    ¬ Is5APFreeF72 A := by
  intro hfree
  obtain ⟨i, hi49, hnot, hAi⟩ := hstrict
  let x := i % 7
  let y := i / 7
  have hpt : ptIdx x y = i := ptIdx_div_mod hi49
  have hnot_xy : inWitness22 (ptIdx x y) = false := by rw [hpt]; exact hnot
  obtain ⟨dx, dy, hnd, h4⟩ := witness22_inclusion_maximal x y hnot_xy
  have hle : lineHitsOf A x y dx dy ≤ 4 :=
    (f72_5ap_free_iff_all_lines_le_4 A).mp hfree x y dx dy hnd
  have hterm_le : ∀ t : Nat,
      (if inWitness22 (ptIdx (x + t * dx) (y + t * dy)) then 1 else 0) ≤
      (if A (ptIdx (x + t * dx) (y + t * dy)) then 1 else 0) := by
    intro t
    cases hwt : inWitness22 (ptIdx (x + t * dx) (y + t * dy))
    · simp
    · have hAt := hsub _ (ptIdx_lt _ _) hwt
      simp [hAt]
  have h0w : inWitness22 (ptIdx (x + 0 * dx) (y + 0 * dy)) = false := by
    simpa [Nat.zero_mul, Nat.add_zero] using hnot_xy
  have h0A : A (ptIdx (x + 0 * dx) (y + 0 * dy)) = true := by
    simpa [Nat.zero_mul, Nat.add_zero, hpt] using hAi
  unfold lineHits at h4
  unfold lineHitsOf at hle
  rw [foldl_range7_eq] at h4 hle
  rw [h0w] at h4
  rw [h0A] at hle
  have ht1 := hterm_le 1
  have ht2 := hterm_le 2
  have ht3 := hterm_le 3
  have ht4 := hterm_le 4
  have ht5 := hterm_le 5
  have ht6 := hterm_le 6
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  simp only [↓reduceIte] at hle
  omega

end Erdos142.F7TwoWitness
