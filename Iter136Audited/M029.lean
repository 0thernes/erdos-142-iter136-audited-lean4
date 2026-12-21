set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M029 — Exact 20-Element Complete Cap-Set Witness in `F_3^4` (Pellegrino 20-Cap)

- **Original atlas filename:** `F3_4_Pellegrino20_Witness.lean`
- **Namespace:** `Erdos142.F3FourCap20`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `C_BoundedOrFinite`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** Module M029 was one of the **3/131** unedited raw
draft extracts in the corpus that already compiled cleanly under Lean 4.36.0 Core
(with zero axioms on its two original theorems `cap20_card` and `cap20_is_capset`).
No mathematical defects were found in either original theorem statement. This
audited version adds Build Standard v1.2.0 compiler hygiene (`autoImplicit = false`,
`relaxedAutoImplicit = false`), removes trailing axiom-printing commands so the
automated verifier audits every public theorem uniformly, documents the exact
verification boundary, and strengthens the two original finite Boolean checks with
algebraic `F_3^4` group laws, Prop-level universal reflections, structural
equivalences, inclusion-maximality (completeness as a cap), unique central
symmetry, and affine hyperplane section bounds.

**Exact formal boundary (what IS proved in standalone zero-Mathlib Lean 4.36.0 Core):**
1. Both original theorems verbatim without weakening: `cap20_card`
   (`setCard81 inCap20 = 20`) and `cap20_is_capset` (`noCollinearTriple81 = true`),
   each proved directly in the Lean kernel with zero axioms.
2. List integrity (`cap20List_length`, `cap20List_sorted`, `cap20List_lt_81`,
   `inCap20_lt_81`) and the full abelian exponent-3 group axioms of `f3Add4` and
   3-AP completion `f3Third4` on `{0..80} ≅ F_3^4` (`f3Add4_lt`, `f3Add4_comm`,
   `f3Add4_zero_right`, `f3Add4_assoc`, `f3Add4_self_three`,
   `f3Add4_third_eq_zero`, `f3Add4_sum_zero_iff_third`, `f3Add4_cancel_left`,
   `f3Third4_involutive`).
3. Universal structural equivalence for EVERY subset `A : Nat → Bool` of `F_3^4`:
   3-AP-freeness (`Is3APFreeF34 A`), absence of distinct collinear triples summing
   to zero (`NoCollinearTripleF34 A`), and hitting every affine line in at most 2
   points (`AllLinesLe2F34 A`) are all formally equivalent
   (`f34_3ap_free_iff_no_collinear`, `f34_3ap_free_iff_all_lines_le_2`).
4. Prop-level universal reflections of the witness (`cap20_no_collinear_triple`,
   `cap20_no_nontrivial_3ap`, `cap20_all_lines_le_2`, `exists_f34_cap_size_20`).
5. Completeness (inclusion-maximality) and exact finite-geometric invariants:
   every one of the 61 points of `F_3^4` outside `inCap20` lies on a 2-secant of
   `inCap20` (`cap20_is_complete_cap`, `cap20_inclusion_maximal`), so no strict
   superset of `inCap20` in `F_3^4` is 3-AP-free (`cap20_not_extendable`); the
   unique outside point `31 = (1, 1, 0, 1)` is a center of symmetry lying on
   exactly 10 secants while all other 60 outside points lie on exactly 3 secants
   (`cap20_center_31_involution`, `cap20_secant_spectrum`); and every affine
   hyperplane meets `inCap20` in at most 9 points, attaining 9
   (`cap20_hyperplane_le_9`, `cap20_hyperplane_attains_9`).

**What is NOT proved here:** Although Pellegrino (1970) proved externally that
the maximum cap size in `AG(4, 3) ≅ F_3^4` is `20`, this Lean module formally
certifies only the 20-element witness lower bound and its inclusion-maximality;
it does **not** formally prove the global upper bound `|A| <= 20` over all cap
sets `A ⊆ F_3^4`, nor any higher-dimensional bound in `F_3^n`, nor Erdős Problem #142.
-/

namespace Erdos142.F3FourCap20

/-! ### Part 1: Original Witness Definitions & Verbatim Theorems -/

def cap20List : List Nat :=
  [0, 1, 3, 9, 15, 16, 19, 25, 26, 27, 35, 59, 61, 62, 63, 64, 70, 73, 74, 80]

def inCap20 (i : Nat) : Bool := cap20List.contains i

def f3Add4 (x y : Nat) : Nat :=
  let a0 := (x % 3 + y % 3) % 3
  let a1 := ((x / 3) % 3 + (y / 3) % 3) % 3
  let a2 := ((x / 9) % 3 + (y / 9) % 3) % 3
  let a3 := ((x / 27) % 3 + (y / 27) % 3) % 3
  a0 + 3 * a1 + 9 * a2 + 27 * a3

def f3Third4 (x y : Nat) : Nat :=
  let s := f3Add4 x y
  f3Add4 s s   -- `-(x + y) = 2*(x + y)` in `F_3^4`!

def setCard81 (A : Nat → Bool) : Nat :=
  (List.range 81).foldl (fun acc i => acc + if A i then 1 else 0) 0

theorem cap20_card : setCard81 inCap20 = 20 := by
  decide

/-- Check that for EVERY distinct pair `(a, b)` in `cap20List`, the unique 3-AP completion
    `-(a + b)` in `F_3^4` is NOT in `cap20List`! -/
def noCollinearTriple81 : Bool :=
  cap20List.all (fun a =>
    cap20List.all (fun b =>
      if a == b then true else !inCap20 (f3Third4 a b)))

theorem cap20_is_capset : noCollinearTriple81 = true := by
  decide

/-! ### Part 2: List Integrity & Exact `F_3^4` Group Algebra -/

/-- `cap20List` has exact length 20. -/
theorem cap20List_length : cap20List.length = 20 := by
  decide

/-- `cap20List` is strictly increasing (hence duplicate-free). -/
theorem cap20List_sorted : cap20List.Pairwise (· < ·) := by
  decide

/-- Every entry of `cap20List` lies in `{0..80}`. -/
theorem cap20List_lt_81 : ∀ i ∈ cap20List, i < 81 := by
  decide

/-- Membership in `inCap20` implies `i < 81`. -/
theorem inCap20_lt_81 {i : Nat} (h : inCap20 i = true) : i < 81 := by
  unfold inCap20 at h
  rw [List.contains_eq_mem, decide_eq_true_eq] at h
  exact cap20List_lt_81 i h

private theorem base3_d0 {a0 a1 a2 a3 : Nat} (h0 : a0 < 3) :
    (a0 + 3 * a1 + 9 * a2 + 27 * a3) % 3 = a0 := by
  omega

private theorem base3_d1 {a0 a1 a2 a3 : Nat} (h0 : a0 < 3) (h1 : a1 < 3) :
    ((a0 + 3 * a1 + 9 * a2 + 27 * a3) / 3) % 3 = a1 := by
  omega

private theorem base3_d2 {a0 a1 a2 a3 : Nat}
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) :
    ((a0 + 3 * a1 + 9 * a2 + 27 * a3) / 9) % 3 = a2 := by
  omega

private theorem base3_d3 {a0 a1 a2 a3 : Nat}
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (h3 : a3 < 3) :
    ((a0 + 3 * a1 + 9 * a2 + 27 * a3) / 27) % 3 = a3 := by
  omega

private theorem base3_lt {a0 a1 a2 a3 : Nat}
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (h3 : a3 < 3) :
    a0 + 3 * a1 + 9 * a2 + 27 * a3 < 81 := by
  omega

private theorem f3Add4_d0 (x y : Nat) :
    f3Add4 x y % 3 = (x % 3 + y % 3) % 3 := by
  unfold f3Add4
  exact base3_d0 (Nat.mod_lt _ (by decide))

private theorem f3Add4_d1 (x y : Nat) :
    (f3Add4 x y / 3) % 3 = ((x / 3) % 3 + (y / 3) % 3) % 3 := by
  unfold f3Add4
  exact base3_d1 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem f3Add4_d2 (x y : Nat) :
    (f3Add4 x y / 9) % 3 = ((x / 9) % 3 + (y / 9) % 3) % 3 := by
  unfold f3Add4
  exact base3_d2 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))

private theorem f3Add4_d3 (x y : Nat) :
    (f3Add4 x y / 27) % 3 = ((x / 27) % 3 + (y / 27) % 3) % 3 := by
  unfold f3Add4
  exact base3_d3 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem base3_decomp {x : Nat} (hx : x < 81) :
    x = x % 3 + 3 * ((x / 3) % 3) + 9 * ((x / 9) % 3) + 27 * ((x / 27) % 3) := by
  have h1 : x = x % 3 + 3 * (x / 3) := by
    have := Nat.div_add_mod x 3
    omega
  have h2 : x / 3 = (x / 3) % 3 + 3 * (x / 9) := by
    have hdiv := Nat.div_add_mod (x / 3) 3
    have h9 : x / 3 / 3 = x / 9 := Nat.div_div_eq_div_mul x 3 3
    rw [h9] at hdiv
    omega
  have h3 : x / 9 = (x / 9) % 3 + 3 * (x / 27) := by
    have hdiv := Nat.div_add_mod (x / 9) 3
    have h27 : x / 9 / 3 = x / 27 := Nat.div_div_eq_div_mul x 9 3
    rw [h27] at hdiv
    omega
  have h4 : (x / 27) % 3 = x / 27 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem base3_ext {x y : Nat} (hx : x < 81) (hy : y < 81)
    (h0 : x % 3 = y % 3)
    (h1 : (x / 3) % 3 = (y / 3) % 3)
    (h2 : (x / 9) % 3 = (y / 9) % 3)
    (h3 : (x / 27) % 3 = (y / 27) % 3) : x = y := by
  rw [base3_decomp hx, base3_decomp hy, h0, h1, h2, h3]

private theorem mod3_add_assoc (a b c : Nat) :
    ((a + b) % 3 + c) % 3 = (a + (b + c) % 3) % 3 := by
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem mod3_three_self (a : Nat) :
    ((a + a) % 3 + a) % 3 = 0 := by
  rw [Nat.mod_add_mod]
  have h : a + a + a = 3 * a := by omega
  rw [h, Nat.mul_mod_right]

private theorem mod3_third_self (a : Nat) :
    ((a % 3 + a % 3) % 3 + (a % 3 + a % 3) % 3) % 3 = a % 3 := by
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  omega

private theorem mod3_3ap_sum (a d : Nat) :
    ((a + (a + d) % 3) % 3 + (a + (d + d) % 3) % 3) % 3 =
    (((a + a) % 3 + a) % 3 + ((d + d) % 3 + d) % 3) % 3 := by
  have hL1 : (a + (a + d) % 3) % 3 = (a + a + d) % 3 := by
    rw [Nat.add_mod_mod]
    congr 1
    omega
  have hL2 : (a + (d + d) % 3) % 3 = (a + d + d) % 3 := by
    rw [Nat.add_mod_mod]
    congr 1
    omega
  have hR1 : ((a + a) % 3 + a) % 3 = (a + a + a) % 3 := Nat.mod_add_mod _ _ _
  have hR2 : ((d + d) % 3 + d) % 3 = (d + d + d) % 3 := Nat.mod_add_mod _ _ _
  rw [hL1, hL2, hR1, hR2, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

/-- `f3Add4` always returns a canonical representative in `{0..80}`. -/
theorem f3Add4_lt (x y : Nat) : f3Add4 x y < 81 := by
  unfold f3Add4
  exact base3_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Addition in `F_3^4` is commutative. -/
theorem f3Add4_comm (x y : Nat) : f3Add4 x y = f3Add4 y x := by
  apply base3_ext (f3Add4_lt x y) (f3Add4_lt y x)
  · rw [f3Add4_d0, f3Add4_d0, Nat.add_comm]
  · rw [f3Add4_d1, f3Add4_d1, Nat.add_comm]
  · rw [f3Add4_d2, f3Add4_d2, Nat.add_comm]
  · rw [f3Add4_d3, f3Add4_d3, Nat.add_comm]

/-- `0` is the additive identity on `{0..80}`. -/
theorem f3Add4_zero_right (x : Nat) (hx : x < 81) : f3Add4 x 0 = x := by
  apply base3_ext (f3Add4_lt x 0) hx
  · rw [f3Add4_d0]; simp
  · rw [f3Add4_d1]; simp
  · rw [f3Add4_d2]; simp
  · rw [f3Add4_d3]; simp

/-- Addition in `F_3^4` is associative. -/
theorem f3Add4_assoc (x y z : Nat) :
    f3Add4 (f3Add4 x y) z = f3Add4 x (f3Add4 y z) := by
  apply base3_ext (f3Add4_lt _ _) (f3Add4_lt _ _)
  · rw [f3Add4_d0, f3Add4_d0, f3Add4_d0, f3Add4_d0]
    exact mod3_add_assoc _ _ _
  · rw [f3Add4_d1, f3Add4_d1, f3Add4_d1, f3Add4_d1]
    exact mod3_add_assoc _ _ _
  · rw [f3Add4_d2, f3Add4_d2, f3Add4_d2, f3Add4_d2]
    exact mod3_add_assoc _ _ _
  · rw [f3Add4_d3, f3Add4_d3, f3Add4_d3, f3Add4_d3]
    exact mod3_add_assoc _ _ _

/-- Characteristic 3: `x + x + x = 0` in `F_3^4`. -/
theorem f3Add4_self_three (x : Nat) : f3Add4 (f3Add4 x x) x = 0 := by
  apply base3_ext (f3Add4_lt _ _) (by decide)
  · rw [f3Add4_d0, f3Add4_d0]
    exact mod3_three_self _
  · rw [f3Add4_d1, f3Add4_d1]
    exact mod3_three_self _
  · rw [f3Add4_d2, f3Add4_d2]
    exact mod3_three_self _
  · rw [f3Add4_d3, f3Add4_d3]
    exact mod3_three_self _

/-- `f3Third4` always returns a canonical representative in `{0..80}`. -/
theorem f3Third4_lt (x y : Nat) : f3Third4 x y < 81 :=
  f3Add4_lt _ _

/-- `f3Third4` is symmetric in its arguments. -/
theorem f3Third4_comm (x y : Nat) : f3Third4 x y = f3Third4 y x := by
  unfold f3Third4
  rw [f3Add4_comm x y]

/-- On the diagonal, `-(x + x) = x` in `F_3^4`. -/
theorem f3Third4_self (x : Nat) (hx : x < 81) : f3Third4 x x = x := by
  apply base3_ext (f3Third4_lt x x) hx
  · unfold f3Third4
    rw [f3Add4_d0, f3Add4_d0]
    exact mod3_third_self x
  · unfold f3Third4
    rw [f3Add4_d1, f3Add4_d1]
    exact mod3_third_self (x / 3)
  · unfold f3Third4
    rw [f3Add4_d2, f3Add4_d2]
    exact mod3_third_self (x / 9)
  · unfold f3Third4
    rw [f3Add4_d3, f3Add4_d3]
    exact mod3_third_self (x / 27)

/-- Exact collinearity sum: `x + y + f3Third4 x y = 0` in `F_3^4`. -/
theorem f3Add4_third_eq_zero (x y : Nat) :
    f3Add4 (f3Add4 x y) (f3Third4 x y) = 0 := by
  unfold f3Third4
  rw [f3Add4_comm (f3Add4 x y)]
  exact f3Add4_self_three (f3Add4 x y)

/-- Left cancellation in `F_3^4` on `{0..80}`. -/
theorem f3Add4_cancel_left {x y z : Nat} (hy : y < 81) (hz : z < 81)
    (h : f3Add4 x y = f3Add4 x z) : y = z := by
  have h1 : f3Add4 (f3Add4 x x) (f3Add4 x y) = f3Add4 (f3Add4 x x) (f3Add4 x z) := by
    rw [h]
  rw [← f3Add4_assoc, f3Add4_self_three, f3Add4_comm 0 y, f3Add4_zero_right y hy] at h1
  rw [← f3Add4_assoc, f3Add4_self_three, f3Add4_comm 0 z, f3Add4_zero_right z hz] at h1
  exact h1

/-- Unique third-point characterization: `x + y + z = 0` in `F_3^4` iff `z = f3Third4 x y`. -/
theorem f3Add4_sum_zero_iff_third {x y z : Nat} (hz : z < 81) :
    f3Add4 (f3Add4 x y) z = 0 ↔ z = f3Third4 x y := by
  constructor
  · intro h0
    have h1 : f3Add4 (f3Add4 x y) z = f3Add4 (f3Add4 x y) (f3Third4 x y) := by
      rw [h0, f3Add4_third_eq_zero]
    exact f3Add4_cancel_left hz (f3Third4_lt x y) h1
  · intro heq
    rw [heq]
    exact f3Add4_third_eq_zero x y

/-- `f3Third4 a` is an involution on `{0..80}`: `f3Third4 a (f3Third4 a b) = b`. -/
theorem f3Third4_involutive {a b : Nat} (hb : b < 81) :
    f3Third4 a (f3Third4 a b) = b := by
  have h0 : f3Add4 (f3Add4 a (f3Third4 a b)) b = 0 := by
    rw [f3Add4_comm a (f3Third4 a b), f3Add4_assoc, f3Add4_comm (f3Third4 a b)]
    exact f3Add4_third_eq_zero a b
  exact ((f3Add4_sum_zero_iff_third hb).mp h0).symm

/-! ### Part 3: Universal Structural Equivalence in `F_3^4` -/

/-- Prop-level 3-AP-freeness in `F_3^4`: no nontrivial 3-term arithmetic progression
    `(x, x + d, x + 2d)` (`d ≠ 0`) lies inside `A`. -/
def Is3APFreeF34 (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, x < 81 → d < 81 → d ≠ 0 →
    ¬ (A x = true ∧ A (f3Add4 x d) = true ∧ A (f3Add4 x (f3Add4 d d)) = true)

/-- Prop-level cap-set condition in `F_3^4`: any three points of `A` summing to `0`
    must be equal (no affine line meets `A` in 3 distinct points). -/
def NoCollinearTripleF34 (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, a < 81 → b < 81 → c < 81 →
    A a = true → A b = true → A c = true →
    f3Add4 (f3Add4 a b) c = 0 → a = b ∧ b = c

/-- Number of hits of `A` along the affine line `{x, x + d, x + 2d}` in `F_3^4`. -/
def lineHitsF34 (A : Nat → Bool) (x d : Nat) : Nat :=
  (if A x then 1 else 0) +
  (if A (f3Add4 x d) then 1 else 0) +
  (if A (f3Add4 x (f3Add4 d d)) then 1 else 0)

/-- Prop-level affine-line cap condition: every affine line in `F_3^4` contains at most
    `2` points of `A`. -/
def AllLinesLe2F34 (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, x < 81 → d < 81 → d ≠ 0 → lineHitsF34 A x d ≤ 2

/-- Universal equivalence in `F_3^4`: `Is3APFreeF34 A ↔ NoCollinearTripleF34 A`. -/
theorem f34_3ap_free_iff_no_collinear (A : Nat → Bool) :
    Is3APFreeF34 A ↔ NoCollinearTripleF34 A := by
  constructor
  · intro hfree a b c ha hb hc hAa hAb hAc hsum
    by_cases hab : a = b
    · subst hab
      have hc_eq : c = a := by
        have h1 := (f3Add4_sum_zero_iff_third hc).mp hsum
        rw [f3Third4_self a ha] at h1
        exact h1
      exact ⟨rfl, hc_eq.symm⟩
    · exfalso
      let d := f3Add4 b (f3Add4 a a)
      have hd_lt : d < 81 := f3Add4_lt b (f3Add4 a a)
      have hxd : f3Add4 a d = b := by
        dsimp only [d]
        rw [f3Add4_comm b (f3Add4 a a), ← f3Add4_assoc, f3Add4_comm a (f3Add4 a a),
            f3Add4_self_three, f3Add4_comm 0 b, f3Add4_zero_right b hb]
      have hd_ne : d ≠ 0 := by
        intro hd0
        rw [hd0, f3Add4_zero_right a ha] at hxd
        exact hab hxd
      have hx2d : f3Add4 a (f3Add4 d d) = c := by
        have h3sum : f3Add4 (f3Add4 a (f3Add4 a d)) (f3Add4 a (f3Add4 d d)) = 0 := by
          have hre : f3Add4 (f3Add4 a (f3Add4 a d)) (f3Add4 a (f3Add4 d d)) =
                     f3Add4 (f3Add4 (f3Add4 a a) a) (f3Add4 (f3Add4 d d) d) := by
            apply base3_ext (f3Add4_lt _ _) (f3Add4_lt _ _)
            · simp only [f3Add4_d0]
              exact mod3_3ap_sum _ _
            · simp only [f3Add4_d1]
              exact mod3_3ap_sum _ _
            · simp only [f3Add4_d2]
              exact mod3_3ap_sum _ _
            · simp only [f3Add4_d3]
              exact mod3_3ap_sum _ _
          rw [hre, f3Add4_self_three a, f3Add4_self_three d, f3Add4_zero_right 0 (by decide)]
        rw [hxd] at h3sum
        have h1 := (f3Add4_sum_zero_iff_third (f3Add4_lt a (f3Add4 d d))).mp h3sum
        have h2 := (f3Add4_sum_zero_iff_third hc).mp hsum
        rw [h1, ← h2]
      exact hfree a d ha hd_lt hd_ne ⟨hAa, by rw [hxd]; exact hAb, by rw [hx2d]; exact hAc⟩
  · intro hcap x d hx hd hdne ⟨h0, h1, h2⟩
    have hsum : f3Add4 (f3Add4 x (f3Add4 x d)) (f3Add4 x (f3Add4 d d)) = 0 := by
      have hre : f3Add4 (f3Add4 x (f3Add4 x d)) (f3Add4 x (f3Add4 d d)) =
                 f3Add4 (f3Add4 (f3Add4 x x) x) (f3Add4 (f3Add4 d d) d) := by
        apply base3_ext (f3Add4_lt _ _) (f3Add4_lt _ _)
        · simp only [f3Add4_d0]
          exact mod3_3ap_sum _ _
        · simp only [f3Add4_d1]
          exact mod3_3ap_sum _ _
        · simp only [f3Add4_d2]
          exact mod3_3ap_sum _ _
        · simp only [f3Add4_d3]
          exact mod3_3ap_sum _ _
      rw [hre, f3Add4_self_three x, f3Add4_self_three d, f3Add4_zero_right 0 (by decide)]
    have heq := (hcap x (f3Add4 x d) (f3Add4 x (f3Add4 d d)) hx (f3Add4_lt x d)
                  (f3Add4_lt x (f3Add4 d d)) h0 h1 h2 hsum).1
    have hxd0 : f3Add4 x d = f3Add4 x 0 := by
      rw [f3Add4_zero_right x hx]
      exact heq.symm
    exact hdne (f3Add4_cancel_left hd (by decide) hxd0)

/-- Universal equivalence in `F_3^4`: `Is3APFreeF34 A ↔ AllLinesLe2F34 A`. -/
theorem f34_3ap_free_iff_all_lines_le_2 (A : Nat → Bool) :
    Is3APFreeF34 A ↔ AllLinesLe2F34 A := by
  constructor
  · intro hfree x d hx hd hdne
    unfold lineHitsF34
    cases h0 : A x <;> cases h1 : A (f3Add4 x d) <;> cases h2 : A (f3Add4 x (f3Add4 d d))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact absurd ⟨h0, h1, h2⟩ (hfree x d hx hd hdne)
  · intro hlines x d hx hd hdne ⟨h0, h1, h2⟩
    have hle := hlines x d hx hd hdne
    unfold lineHitsF34 at hle
    rw [h0, h1, h2] at hle
    simp only [↓reduceIte] at hle
    omega

/-! ### Part 4: Prop-Level Soundness Reflections & Existence Certificate for `cap20` -/

/-- Prop-level reflection of `cap20_is_capset`: no three distinct points of `inCap20`
    sum to `0` in `F_3^4`. -/
theorem cap20_no_collinear_triple : NoCollinearTripleF34 inCap20 := by
  intro a b c ha hb hc hAa hAb hAc hsum
  by_cases hab : a = b
  · subst hab
    have hc_eq : c = a := by
      have h1 := (f3Add4_sum_zero_iff_third hc).mp hsum
      rw [f3Third4_self a ha] at h1
      exact h1
    exact ⟨rfl, hc_eq.symm⟩
  · exfalso
    have hraw := cap20_is_capset
    unfold noCollinearTriple81 at hraw
    rw [List.all_eq_true] at hraw
    have ha_mem : a ∈ cap20List := by
      unfold inCap20 at hAa
      rwa [List.contains_eq_mem, decide_eq_true_eq] at hAa
    have hb_mem : b ∈ cap20List := by
      unfold inCap20 at hAb
      rwa [List.contains_eq_mem, decide_eq_true_eq] at hAb
    have h1 := hraw a ha_mem
    rw [List.all_eq_true] at h1
    have h2 := h1 b hb_mem
    have hneq : (a == b) = false := beq_false_of_ne hab
    rw [hneq] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
    have hc_eq : c = f3Third4 a b := (f3Add4_sum_zero_iff_third hc).mp hsum
    rw [hc_eq] at hAc
    rw [h2] at hAc
    exact Bool.noConfusion hAc

/-- Prop-level 3-AP-freeness of `inCap20` across all basepoints and nonzero steps in `F_3^4`. -/
theorem cap20_no_nontrivial_3ap : Is3APFreeF34 inCap20 :=
  (f34_3ap_free_iff_no_collinear inCap20).mpr cap20_no_collinear_triple

/-- Every affine line in `F_3^4` meets `inCap20` in at most `2` points. -/
theorem cap20_all_lines_le_2 : AllLinesLe2F34 inCap20 :=
  (f34_3ap_free_iff_all_lines_le_2 inCap20).mp cap20_no_nontrivial_3ap

/-- Concrete existence certificate: `F_3^4` contains a 20-element cap set (3-AP-free subset). -/
theorem exists_f34_cap_size_20 :
    ∃ A : Nat → Bool, setCard81 A = 20 ∧ Is3APFreeF34 A :=
  ⟨inCap20, cap20_card, cap20_no_nontrivial_3ap⟩

/-! ### Part 5: Completeness (Inclusion-Maximality), Symmetry Center & Hyperplane Sections -/

/-- Every point `z < 81` outside `inCap20` lies on at least one 2-secant of `inCap20`. -/
def allOutsideOn2Secant : Bool :=
  (List.range 81).all (fun z =>
    if inCap20 z then true
    else cap20List.any (fun a =>
      let b := f3Third4 a z
      a != b && inCap20 b))

/-- Finite kernel certificate that `inCap20` is a complete cap in `F_3^4`. -/
theorem cap20_is_complete_cap : allOutsideOn2Secant = true := by
  decide

/-- Prop-level inclusion-maximality: every point `z < 81` outside `inCap20` is collinear
    with two distinct points `a, b` of `inCap20`. -/
theorem cap20_inclusion_maximal (z : Nat) (hz : z < 81) (hnot : inCap20 z = false) :
    ∃ a b : Nat, a < 81 ∧ b < 81 ∧ a ≠ b ∧
      inCap20 a = true ∧ inCap20 b = true ∧ f3Add4 (f3Add4 a b) z = 0 := by
  have hraw := cap20_is_complete_cap
  unfold allOutsideOn2Secant at hraw
  rw [List.all_eq_true] at hraw
  have hz' := hraw z (List.mem_range.mpr hz)
  rw [hnot] at hz'
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
             bne_iff_ne] at hz'
  obtain ⟨a, ha_mem, hab_ne, hb_in⟩ := hz'
  have ha_lt : a < 81 := cap20List_lt_81 a ha_mem
  have ha_in : inCap20 a = true := by
    unfold inCap20
    rw [List.contains_eq_mem, decide_eq_true_eq]
    exact ha_mem
  refine ⟨a, f3Third4 a z, ha_lt, f3Third4_lt a z, hab_ne, ha_in, hb_in, ?_⟩
  rw [f3Add4_comm a (f3Third4 a z), f3Add4_assoc, f3Add4_comm (f3Third4 a z),
      f3Add4_third_eq_zero]

/-- No strict superset of `inCap20` inside `F_3^4` remains 3-AP-free. -/
theorem cap20_not_extendable (A : Nat → Bool)
    (hsub : ∀ i : Nat, i < 81 → inCap20 i = true → A i = true)
    (hstrict : ∃ i : Nat, i < 81 ∧ inCap20 i = false ∧ A i = true) :
    ¬ Is3APFreeF34 A := by
  intro hfree
  have hcap := (f34_3ap_free_iff_no_collinear A).mp hfree
  obtain ⟨z, hz, hz_not, hAz⟩ := hstrict
  obtain ⟨a, b, ha, hb, hab, hAa_cap, hAb_cap, hsum⟩ := cap20_inclusion_maximal z hz hz_not
  have hAa : A a = true := hsub a ha hAa_cap
  have hAb : A b = true := hsub b hb hAb_cap
  have heq := hcap a b z ha hb hz hAa hAb hAz hsum
  exact hab heq.1

/-- Number of unordered 2-secants `{a, b}` (`a < b`) of `inCap20` passing through `z`. -/
def secantCount81 (z : Nat) : Nat :=
  cap20List.foldl (fun acc a =>
    let b := f3Third4 a z
    acc + if a < b && inCap20 b then 1 else 0) 0

/-- Central symmetry around the unique outside center `31 = (1, 1, 0, 1) ∈ F_3^4`:
    `a ↦ f3Third4 a 31` is a fixed-point-free involution pairing `inCap20` into 10 chords. -/
theorem cap20_center_31_involution :
    ∀ a : Fin 81, inCap20 a.val = true →
      inCap20 (f3Third4 a.val 31) = true ∧ f3Third4 a.val 31 ≠ a.val := by
  decide

/-- Exact outside 2-secant spectrum of `inCap20`: the unique center `31` lies on `10`
    chords and every other outside point (all 60 of them) lies on exactly `3` chords
    (`10 + 60 * 3 = 190 = C(20, 2)`). -/
theorem cap20_secant_spectrum :
    inCap20 31 = false ∧
    secantCount81 31 = 10 ∧
    (∀ z : Fin 81, inCap20 z.val = false → z.val ≠ 31 → secantCount81 z.val = 3) := by
  decide

/-- Standard dot product in `F_3^4` (modulo 3). -/
def f3Dot4 (v x : Nat) : Nat :=
  ((v % 3) * (x % 3) +
   ((v / 3) % 3) * ((x / 3) % 3) +
   ((v / 9) % 3) * ((x / 9) % 3) +
   ((v / 27) % 3) * ((x / 27) % 3)) % 3

/-- Number of points of `inCap20` on the affine hyperplane `{x ∈ F_3^4 : v · x = c (mod 3)}`. -/
def hyperplaneHits81 (v c : Nat) : Nat :=
  cap20List.foldl (fun acc x => acc + if f3Dot4 v x == c then 1 else 0) 0

/-- Every affine hyperplane in `F_3^4` intersects `inCap20` in at most `9` points
    (matching the `F_3^3` cap-set maximum `9`). -/
theorem cap20_hyperplane_le_9 :
    ∀ v : Fin 81, v.val ≠ 0 → ∀ c : Fin 3, hyperplaneHits81 v.val c.val ≤ 9 := by
  decide

/-- The hyperplane section bound `9` is attained (e.g., `v = 3`, `c = 0` has `9` hits). -/
theorem cap20_hyperplane_attains_9 :
    ∃ v : Fin 81, v.val ≠ 0 ∧ ∃ c : Fin 3, hyperplaneHits81 v.val c.val = 9 :=
  ⟨⟨3, by decide⟩, by decide, ⟨0, by decide⟩, by decide⟩

end Erdos142.F3FourCap20
