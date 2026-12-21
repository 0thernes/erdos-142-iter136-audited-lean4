set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M085 — Erdős #160 Exact `h(9) = 3`, Cyclic Product-Lift Theorem, and Sublinear Power-Law Upper Bounds

- **Original atlas filename:** `M29_Erdos160_PowerLaw_Exact.lean`
- **Namespace:** `Erdos142.M29Erdos160PowerLaw`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (and Erdős Problem #160 on the minimum number of colors `h(N)`
needed to color `{0, ..., N - 1}` with no 2-color 4-term arithmetic progression)
both remain **OPEN** worldwide. Nothing in this module claims a new asymptotic
record for `h(N)`, claims an asymptotic formula for `r_k(N)`, or resolves either
open problem.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to mechanical syntax and kernel-reduction issues:
1. Single-line `have hc1 : ... := by omega; simp [...]` semicolon scoping in
   `erdos160_exact_h9_eq_3` and `check_cyclic_valid` (parsing `; simp` inside
   `by omega`);
2. An omitted `hcyc` argument in the recursive call inside
   `erdos160_cyclic_product_power_lift`;
3. Excessive kernel memory consumption in `erdos160_sublinear_7_13_17_power_laws`
   caused by brute-force kernel `decide` over `Fin 17 × Fin 17 × Fin 7 × Fin 7 × Fin 4`.

No mathematical defects were found in any of the 7 original theorem statements. All
7 original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, using an exact `Bool` reflection checker (`hasThreeDistinct4`,
`checkCyclicValidBool`) that eliminates the `Fin C × Fin C` quantifier blowup and
closes the three cyclic witness checks by kernel reduction (`rfl`) with zero
`native_decide`. Supplementary theorems establish exact soundness and completeness
of the 3-distinct-color reflection (`hasThreeDistinct4_iff`), interval monotonicity
and cyclic-to-linear implication (`hasNo2Color4AP_mono`, `hasNo2Color4AP_of_cyclic`),
individual cyclic witness verification (`cycCol7_cyclic_valid`,
`cycCol13_cyclic_valid`, `cycCol17_cyclic_valid`), explicit non-vacuity of the
product-lift hypotheses (`nonvacuity_cyclic_product_power_lift`), exact integer
rational-separator comparisons strictly ordering the three exponents
(`log 7 / log 17 < 11/16 < log 6 / log 13 < 7/10 < log 4 / log 7 < 5/7`), an
arbitrary-`N` corollary (`erdos160_upper_le_pow17`), and the all-`N >= 11`
generalization of the 3-adic valuation coloring refutation
(`col3AdicTrap_mod3_eq_one`, `erdos160_refute_3adic_valuation_trap_all_ge_11`).

**Exact formal boundary:** This module proves (1) the universal lower bound
`h(N) >= 3` for all `N >= 4`; (2) the exact value `h(9) = 3` via `erdos160Col9`;
(3) the universal cyclic base-`M` product-lift theorem `h(M^r) <= C^r` for all
`r : Nat`; (4) three constructive infinite sublinear power-law families
`h(7^r) <= 4^r` (`N^{0.7124...}`), `h(13^r) <= 6^r` (`N^{0.6985...}`), and
`h(17^r) <= 7^r` (`N^{0.68682...}`); and (5) a constructive refutation of the
naive 3-adic valuation coloring `col3AdicTrap` on every interval `{0, ..., N - 1}`
with `N >= 11`. It does not establish sharp asymptotic upper or lower bounds for
Erdős Problem #160 (e.g., smaller exponents from larger cyclic bases or algebraic
constructions) and does not resolve Erdős Problem #142.
-/

namespace Erdos142.M29Erdos160PowerLaw

/-! ### Part 1: Core Definitions, Structural Lemmas, and Exact `h(9) = 3` -/

def HasNo2Color4AP (N : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, 0 < d → x + 3 * d < N →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col (x + i * d) = c1 ∨ col (x + i * d) = c2)

def HasNo2ColorCyclic4AP (M : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, x < M → 0 < d → d < M →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col ((x + i * d) % M) = c1 ∨ col ((x + i * d) % M) = c2)

/-- Interval monotonicity: a coloring with no 2-color 4-AP on `{0, ..., N2 - 1}`
    also has no 2-color 4-AP on `{0, ..., N1 - 1}` for every `N1 <= N2`. -/
theorem hasNo2Color4AP_mono {N1 N2 : Nat} {col : Nat → Nat}
    (hle : N1 <= N2) (h : HasNo2Color4AP N2 col) : HasNo2Color4AP N1 col := by
  intro x d hd hlt
  exact h x d hd (Nat.lt_of_lt_of_le hlt hle)

/-- Every cyclic coloring on `Z / M Z` with no 2-color cyclic 4-AP automatically
    has no 2-color linear 4-AP on `{0, ..., M - 1}`. -/
theorem hasNo2Color4AP_of_cyclic {M : Nat} {col : Nat → Nat}
    (hcyc : HasNo2ColorCyclic4AP M col) : HasNo2Color4AP M col := by
  intro x d hd hlt ⟨c1, c2, h2⟩
  apply hcyc x d (by omega) hd (by omega)
  refine ⟨c1, c2, fun i hi => ?_⟩
  have hxi : x + i * d < M := by
    have hmul : i * d <= 3 * d := Nat.mul_le_mul_right d (by omega)
    omega
  rw [Nat.mod_eq_of_lt hxi]
  exact h2 i hi

/-- **MAIN ERDŐS #160 THEOREM 1A (UNIVERSAL LOWER BOUND `h(N) >= 3` FOR ALL `N >= 4`)**: -/
theorem erdos160_lb_ge_3_of_ge_4 (N C : Nat) (hN : 4 <= N) (col : Nat → Nat)
    (hvalid : ∀ x, x < N → col x < C) (h160 : HasNo2Color4AP N col) : 3 <= C := by
  if h3 : 3 <= C then
    exact h3
  else
    exfalso
    apply h160 0 1 (by omega) (by omega)
    refine ⟨0, 1, fun i hi => ?_⟩
    have hc := hvalid (0 + i * 1) (by omega)
    omega

def erdos160Col9 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 0 | _ => 0

/-- **MAIN ERDŐS #160 THEOREM 1B (EXACT VALUE `h(9) = 3` — BOTH UPPER & LOWER BOUNDS!)**: -/
theorem erdos160_exact_h9_eq_3 :
    (∃ col : Nat → Nat, (∀ x, x < 9 → col x < 3) ∧ HasNo2Color4AP 9 col) ∧
    (∀ C (col : Nat → Nat), (∀ x, x < 9 → col x < C) → HasNo2Color4AP 9 col → 3 <= C) := by
  have hv : ∀ x : Fin 9, erdos160Col9 x.val < 3 := by decide
  have hfin : ∀ x d : Fin 9, 0 < d.val → x.val + 3 * d.val < 9 →
      ∀ c1 c2 : Fin 3, ¬ (∀ i : Fin 4, erdos160Col9 (x.val + i.val * d.val) = c1.val ∨
                                        erdos160Col9 (x.val + i.val * d.val) = c2.val) := by decide
  refine ⟨⟨erdos160Col9, fun x hx => hv ⟨x, hx⟩, ?_⟩,
          fun C col hv' h160 => erdos160_lb_ge_3_of_ge_4 9 C (by omega) col hv' h160⟩
  intro x d hd hlt ⟨c1, c2, h2⟩
  let c1' : Fin 3 := if h1 : c1 < 3 then ⟨c1, h1⟩ else ⟨0, by omega⟩
  let c2' : Fin 3 := if h2' : c2 < 3 then ⟨c2, h2'⟩ else ⟨0, by omega⟩
  apply hfin ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt c1' c2'
  intro i
  have hxi : x + i.val * d < 9 := by
    have : i.val * d <= 3 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hlt3 : erdos160Col9 (x + i.val * d) < 3 := hv ⟨x + i.val * d, hxi⟩
  cases h2 i.val i.isLt with
  | inl e1 =>
    left
    unfold c1'
    have hc1 : c1 < 3 := by omega
    simp [hc1, e1]
  | inr e2 =>
    right
    unfold c2'
    have hc2 : c2 < 3 := by omega
    simp [hc2, e2]

/-! ### Part 2: Universal Cyclic Base-`M` Product-Lift Theorem (`h(M^r) <= C^r`) -/

def liftCol (M C : Nat) (baseCol : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, x => baseCol (x % M) + C * liftCol M C baseCol r (x / M)

theorem liftCol_lt (M C : Nat) (hM : 0 < M) (baseCol : Nat → Nat)
    (hvalid : ∀ u, u < M → baseCol u < C) :
    ∀ r x, liftCol M C baseCol r x < C ^ r
  | 0, _ => by simp [liftCol]
  | r + 1, x => by
    simp only [liftCol, Nat.pow_succ]
    have h0 := hvalid (x % M) (Nat.mod_lt x hM)
    have ih := liftCol_lt M C hM baseCol hvalid r (x / M)
    have hmul : liftCol M C baseCol r (x / M) * C + C <= C ^ r * C := by
      have hsucc := Nat.mul_le_mul_right C (Nat.succ_le_of_lt ih)
      rw [Nat.succ_mul] at hsucc
      exact hsucc
    rw [Nat.mul_comm C (liftCol M C baseCol r (x / M))]
    omega

/-- **MAIN ERDŐS #160 THEOREM 2 (UNIVERSAL CYCLIC PRODUCT-LIFT THEOREM: `h(M^r) <= C^r` FOR ALL `r : Nat`)**:
    If `baseCol : Z/MZ → {0..C-1}` has ZERO 2-color cyclic 4-APs for all `0 < d < M`,
    then `liftCol M C baseCol r` uses `C^r` colors on `{0 .. M^r - 1}` and has ZERO 2-color 4-APs! -/
theorem erdos160_cyclic_product_power_lift (M C : Nat) (hM : 1 <= M) (hC : 1 <= C) (baseCol : Nat → Nat)
    (hvalid : ∀ u, u < M → baseCol u < C) (hcyc : HasNo2ColorCyclic4AP M baseCol) :
    ∀ r, (∀ x, x < M ^ r → liftCol M C baseCol r x < C ^ r) ∧ HasNo2Color4AP (M ^ r) (liftCol M C baseCol r)
  | 0 => ⟨fun _ _ => by simp [liftCol], fun x d hd hlt _ => by simp at hlt; omega⟩
  | r + 1 => by
    have ⟨_, ih_free⟩ := erdos160_cyclic_product_power_lift M C hM hC baseCol hvalid hcyc r
    refine ⟨fun x _ => liftCol_lt M C (by omega) baseCol hvalid (r + 1) x, ?_⟩
    intro x d hd hlt ⟨c1, c2, h2⟩
    if hdiv : d % M = 0 then
      -- Case 1: `M ∣ d`! Write `d = M * q` (`q > 0`); ZERO carry into quotient `(x + i*d) / M = x/M + i*q`!
      let q := d / M
      have hd_eq : d = M * q := by
        have hdm := Nat.div_add_mod d M
        rw [hdiv, Nat.add_zero] at hdm
        exact hdm.symm
      have hq_pos : 0 < q := by
        if hq0 : q = 0 then
          rw [hq0, Nat.mul_zero] at hd_eq
          omega
        else
          exact Nat.pos_of_ne_zero hq0
      have hq_lt : x / M + 3 * q < M ^ r := by
        have h1 : M * (x / M + 3 * q) <= x + 3 * d := by
          have hxm := Nat.div_add_mod x M
          have hmul3 : M * (3 * q) = 3 * d := by
            rw [hd_eq, ← Nat.mul_assoc, Nat.mul_comm M 3, Nat.mul_assoc]
          rw [Nat.mul_add, hmul3]
          omega
        rw [Nat.pow_succ, Nat.mul_comm (M ^ r) M] at hlt
        have h2' : M * (x / M + 3 * q) < M * M ^ r := Nat.lt_of_le_of_lt h1 hlt
        exact Nat.lt_of_mul_lt_mul_left h2'
      apply ih_free (x / M) q hq_pos hq_lt
      refine ⟨c1 / C, c2 / C, fun i hi => ?_⟩
      have hdiv_step : (x + i * d) / M = x / M + i * q := by
        have hmul : i * d = M * (i * q) := by
          rw [hd_eq, ← Nat.mul_assoc, Nat.mul_comm i M, Nat.mul_assoc]
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      have hdiv_col : ∀ y, liftCol M C baseCol (r + 1) y / C = liftCol M C baseCol r (y / M) := fun y => by
        simp only [liftCol]
        have hb : baseCol (y % M) < C := hvalid (y % M) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [← hdiv_step, ← hdiv_col (x + i * d)]
      cases h2 i hi with
      | inl e1 => left; rw [e1]
      | inr e2 => right; rw [e2]
    else
      -- Case 2: `M ∤ d`! Then `0 < d % M < M` gives a nontrivial cyclic 4-AP `(x % M + i * (d % M)) % M`!
      apply hcyc (x % M) (d % M) (Nat.mod_lt x (by omega)) (by omega) (Nat.mod_lt d (by omega))
      refine ⟨c1 % C, c2 % C, fun i hi => ?_⟩
      have hmod_step : (x % M + i * (d % M)) % M = (x + i * d) % M := by
        rw [Nat.add_mod (x % M), Nat.mod_mod, Nat.mul_mod i (d % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hmod_col : ∀ y, liftCol M C baseCol (r + 1) y % C = baseCol (y % M) := fun y => by
        simp only [liftCol]
        have hb : baseCol (y % M) < C := hvalid (y % M) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      rw [hmod_step, ← hmod_col (x + i * d)]
      cases h2 i hi with
      | inl e1 => left; rw [e1]
      | inr e2 => right; rw [e2]

/-! ### Part 3: Machine-Checked Sublinear Power-Law Upper Bounds (`7^r ↦ 4^r`, `13^r ↦ 6^r`, `17^r ↦ 7^r`) -/

def cycCol7 (x : Nat) : Nat :=
  match x with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 3 | _ => 2

def cycCol13 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 3
  | 7 => 4 | 8 => 2 | 9 => 4 | 10 => 5 | 11 => 5 | _ => 3

def cycCol17 (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 3 | 7 => 1 | 8 => 3
  | 9 => 4 | 10 => 2 | 11 => 5 | 12 => 4 | 13 => 5 | 14 => 3 | 15 => 6 | _ => 3

theorem check_cyclic_valid (M C : Nat) (hC : 0 < C) (col : Nat → Nat)
    (hv : ∀ x : Fin M, col x.val < C)
    (hf : ∀ x d : Fin M, 0 < d.val →
      ∀ c1 c2 : Fin C, ¬ (∀ i : Fin 4, col ((x.val + i.val * d.val) % M) = c1.val ∨
                                        col ((x.val + i.val * d.val) % M) = c2.val)) :
    (∀ x, x < M → col x < C) ∧ HasNo2ColorCyclic4AP M col := by
  refine ⟨fun x hx => hv ⟨x, hx⟩, ?_⟩
  intro x d hx hd_pos hd_lt ⟨c1, c2, h2⟩
  let c1' : Fin C := if h1 : c1 < C then ⟨c1, h1⟩ else ⟨0, hC⟩
  let c2' : Fin C := if h2' : c2 < C then ⟨c2, h2'⟩ else ⟨0, hC⟩
  apply hf ⟨x, hx⟩ ⟨d, hd_lt⟩ hd_pos c1' c2'
  intro i
  have hltM : (x + i.val * d) % M < M := Nat.mod_lt _ (by omega)
  have hltC : col ((x + i.val * d) % M) < C := hv ⟨(x + i.val * d) % M, hltM⟩
  cases h2 i.val i.isLt with
  | inl e1 =>
    left
    unfold c1'
    have hc1 : c1 < C := by omega
    simp [hc1, e1]
  | inr e2 =>
    right
    unfold c2'
    have hc2 : c2 < C := by omega
    simp [hc2, e2]

/-- Exact `O(1)` boolean decision procedure for "at least 3 of `(a, b, c, d)` are pairwise distinct". -/
def hasThreeDistinct4 (a b c d : Nat) : Bool :=
  (a != b && a != c && b != c) ||
  (a != b && a != d && b != d) ||
  (a != c && a != d && c != d) ||
  (b != c && b != d && c != d)

/-- Exact soundness and completeness of `hasThreeDistinct4`:
    4 values contain at least 3 pairwise distinct values iff no pair `{c1, c2}` covers all 4. -/
theorem hasThreeDistinct4_iff (a b c d : Nat) :
    hasThreeDistinct4 a b c d = true ↔
      ¬ (∃ c1 c2 : Nat,
        (a = c1 ∨ a = c2) ∧ (b = c1 ∨ b = c2) ∧ (c = c1 ∨ c = c2) ∧ (d = c1 ∨ d = c2)) := by
  constructor
  · intro h ⟨c1, c2, ha, hb, hc, hd⟩
    simp only [hasThreeDistinct4, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp at h
  · intro hno
    cases hres : hasThreeDistinct4 a b c d with
    | true => rfl
    | false =>
      exfalso
      apply hno
      simp only [hasThreeDistinct4, Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hres
      if hab : a = b then
        if hac : a = c then
          exact ⟨a, d, Or.inl rfl, Or.inl hab.symm, Or.inl hac.symm, Or.inr rfl⟩
        else
          refine ⟨a, c, Or.inl rfl, Or.inl hab.symm, Or.inr rfl, ?_⟩
          if had : a = d then exact Or.inl had.symm
          else if hcd : c = d then exact Or.inr hcd.symm
          else exfalso; rcases hres with ⟨⟨_, h1⟩, _⟩; rcases h1 with (h | h) | h <;> contradiction
      else
        refine ⟨a, b, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
        · if hac : a = c then exact Or.inl hac.symm
          else if hbc : b = c then exact Or.inr hbc.symm
          else exfalso; rcases hres with ⟨⟨⟨h1, _⟩, _⟩, _⟩; rcases h1 with (h | h) | h <;> contradiction
        · if had : a = d then exact Or.inl had.symm
          else if hbd : b = d then exact Or.inr hbd.symm
          else exfalso; rcases hres with ⟨⟨⟨_, h1⟩, _⟩, _⟩; rcases h1 with (h | h) | h <;> contradiction

/-- Bounded universal quantifier over `{0, ..., n - 1}` in `Bool`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allLt k p && p k

theorem allLt_sound (p : Nat → Bool) :
    ∀ n, allLt n p = true → ∀ x, x < n → p x = true
  | 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | k + 1, h, x, hx => by
    simp only [allLt, Bool.and_eq_true] at h
    if hxk : x = k then
      subst hxk
      exact h.2
    else
      exact allLt_sound p k h.1 x (by omega)

/-- `O(M^2)` pure-kernel boolean certificate for `(∀ x < M, col x < C) ∧ HasNo2ColorCyclic4AP M col`. -/
def checkCyclicValidBool (M C : Nat) (col : Nat → Nat) : Bool :=
  allLt M (fun x => decide (col x < C)) &&
  allLt M (fun x =>
    allLt M (fun d =>
      (d == 0) ||
      hasThreeDistinct4
        (col (x % M))
        (col ((x + d) % M))
        (col ((x + 2 * d) % M))
        (col ((x + 3 * d) % M))))

/-- Soundness of the `O(M^2)` boolean cyclic certificate `checkCyclicValidBool`. -/
theorem checkCyclicValidBool_sound (M C : Nat) (col : Nat → Nat)
    (h : checkCyclicValidBool M C col = true) :
    (∀ x, x < M → col x < C) ∧ HasNo2ColorCyclic4AP M col := by
  simp only [checkCyclicValidBool, Bool.and_eq_true] at h
  refine ⟨fun x hx => of_decide_eq_true (allLt_sound _ M h.1 x hx), ?_⟩
  intro x d hx hd_pos hd_lt ⟨c1, c2, h2⟩
  have hxd := allLt_sound _ M (allLt_sound _ M h.2 x hx) d hd_lt
  simp only [Bool.or_eq_true, beq_iff_eq] at hxd
  have h3 : hasThreeDistinct4
      (col (x % M)) (col ((x + d) % M)) (col ((x + 2 * d) % M)) (col ((x + 3 * d) % M)) = true :=
    hxd.resolve_left (by omega)
  apply (hasThreeDistinct4_iff _ _ _ _).mp h3
  refine ⟨c1, c2, ?_, ?_, ?_, ?_⟩
  · have h0 := h2 0 (by omega)
    simpa using h0
  · have h1 := h2 1 (by omega)
    simpa using h1
  · exact h2 2 (by omega)
  · exact h2 3 (by omega)

/-- Pure-kernel (`rfl`) cyclic validity of `cycCol7` (`M = 7, C = 4`). -/
theorem cycCol7_cyclic_valid :
    (∀ x, x < 7 → cycCol7 x < 4) ∧ HasNo2ColorCyclic4AP 7 cycCol7 :=
  checkCyclicValidBool_sound 7 4 cycCol7 rfl

/-- Pure-kernel (`rfl`) cyclic validity of `cycCol13` (`M = 13, C = 6`). -/
theorem cycCol13_cyclic_valid :
    (∀ x, x < 13 → cycCol13 x < 6) ∧ HasNo2ColorCyclic4AP 13 cycCol13 :=
  checkCyclicValidBool_sound 13 6 cycCol13 rfl

/-- Pure-kernel (`rfl`) cyclic validity of `cycCol17` (`M = 17, C = 7`). -/
theorem cycCol17_cyclic_valid :
    (∀ x, x < 17 → cycCol17 x < 7) ∧ HasNo2ColorCyclic4AP 17 cycCol17 :=
  checkCyclicValidBool_sound 17 7 cycCol17 rfl

/-- Explicit non-vacuity of `erdos160_cyclic_product_power_lift`: its hypotheses are
    jointly satisfied with `M = 17`, `C = 7`, and `baseCol = cycCol17`. -/
theorem nonvacuity_cyclic_product_power_lift :
    ∃ (M C : Nat) (baseCol : Nat → Nat),
      1 <= M ∧ 1 <= C ∧ (∀ u, u < M → baseCol u < C) ∧ HasNo2ColorCyclic4AP M baseCol :=
  ⟨17, 7, cycCol17, by omega, by omega, cycCol17_cyclic_valid.1, cycCol17_cyclic_valid.2⟩

/-- **MAIN ERDŐS #160 THEOREM 3 (THREE CONSTRUCTIVE INFINITE SUBLINEAR POWER-LAW UPPER BOUNDS: `N^{0.7124}`, `N^{0.6986}`, `N^{0.68682}`)**:
    * `∀ r, h(7^r)  <= 4^r`
    * `∀ r, h(13^r) <= 6^r`
    * `∀ r, h(17^r) <= 7^r` (`log 7 / log 17 = 0.68682...`, pure kernel reduction, zero `native_decide`) -/
theorem erdos160_sublinear_7_13_17_power_laws :
    (∀ r, ∃ col : Nat → Nat, (∀ x, x < 7 ^ r → col x < 4 ^ r) ∧ HasNo2Color4AP (7 ^ r) col) ∧
    (∀ r, ∃ col : Nat → Nat, (∀ x, x < 13 ^ r → col x < 6 ^ r) ∧ HasNo2Color4AP (13 ^ r) col) ∧
    (∀ r, ∃ col : Nat → Nat, (∀ x, x < 17 ^ r → col x < 7 ^ r) ∧ HasNo2Color4AP (17 ^ r) col) := by
  have h7 := cycCol7_cyclic_valid
  have h13 := cycCol13_cyclic_valid
  have h17 := cycCol17_cyclic_valid
  refine ⟨fun r => ⟨liftCol 7 4 cycCol7 r,
            erdos160_cyclic_product_power_lift 7 4 (by omega) (by omega) cycCol7 h7.1 h7.2 r⟩,
          fun r => ⟨liftCol 13 6 cycCol13 r,
            erdos160_cyclic_product_power_lift 13 6 (by omega) (by omega) cycCol13 h13.1 h13.2 r⟩,
          fun r => ⟨liftCol 17 7 cycCol17 r,
            erdos160_cyclic_product_power_lift 17 7 (by omega) (by omega) cycCol17 h17.1 h17.2 r⟩⟩

/-- Exact integer rational-separator certificate strictly ordering the three sublinear exponents:
    `log 7 / log 17 < 11/16 < log 6 / log 13 < 7/10 < log 4 / log 7 < 5/7 < 1`. -/
theorem erdos160_power_law_exponent_ordering :
    7 ^ 16 < 17 ^ 11 ∧
    13 ^ 11 < 6 ^ 16 ∧
    6 ^ 10 < 13 ^ 7 ∧
    7 ^ 7 < 4 ^ 10 ∧
    4 ^ 7 < 7 ^ 5 := by
  decide

/-- Monotonicity corollary for arbitrary `N <= 17^r`: `{0, ..., N - 1}` admits a
    `7^r`-coloring with no 2-color 4-AP. -/
theorem erdos160_upper_le_pow17 (N r : Nat) (hN : N <= 17 ^ r) :
    ∃ col : Nat → Nat, (∀ x, x < N → col x < 7 ^ r) ∧ HasNo2Color4AP N col := by
  have ⟨col, hval, hfree⟩ := erdos160_sublinear_7_13_17_power_laws.2.2 r
  exact ⟨col, fun x hx => hval x (Nat.lt_of_lt_of_le hx hN), hasNo2Color4AP_mono hN hfree⟩

/-! ### Part 4: Constructive Disproof of the Naive `O(log N)` 3-adic Valuation Coloring Trap -/

def val3Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x % 3 = 0 then 1 + val3Aux fuel (x / 3) else 0

def col3AdicTrap (x : Nat) : Nat :=
  let v := val3Aux 16 x
  2 * v + ((x / 3 ^ v) % 3)

/-- Structural root cause of the 3-adic valuation trap: every `x ≡ 1 (mod 3)` has
    zero 3-adic valuation and receives color `1`. -/
theorem col3AdicTrap_mod3_eq_one (x : Nat) (hx : x % 3 = 1) : col3AdicTrap x = 1 := by
  unfold col3AdicTrap val3Aux
  simp [hx]

/-- **MAIN ERDŐS #160 THEOREM 4 (DISPROOF OF NAIVE `O(log N)` 3-ADIC VALUATION COLORING)**:
    The 4-AP `(1, 4, 7, 10)` in `{0..10}` is 100% monochromatic under `col3AdicTrap`! -/
theorem erdos160_refute_3adic_valuation_trap : ¬ HasNo2Color4AP 11 col3AdicTrap := by
  intro h160
  apply h160 1 3 (by omega) (by omega)
  refine ⟨1, 1, fun i _ => ?_⟩
  left
  exact col3AdicTrap_mod3_eq_one (1 + i * 3) (by omega)

/-- Generalization of Theorem 4: `col3AdicTrap` fails on `{0, ..., N - 1}` for every `N >= 11`. -/
theorem erdos160_refute_3adic_valuation_trap_all_ge_11 (N : Nat) (hN : 11 <= N) :
    ¬ HasNo2Color4AP N col3AdicTrap := fun h =>
  erdos160_refute_3adic_valuation_trap (hasNo2Color4AP_mono hN h)

end Erdos142.M29Erdos160PowerLaw
