set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M094 — Master `r_k(N)` Hierarchy/Fekete Tiling Laws, Mixed-Base Erdős #160 Product Lift, and Universal Exponential Separation Ladder

- **Original atlas filename:** `Iter99_GrandUnified_Erdos142_CrownAudit.lean`
- **Namespace:** `Erdos142.Iter99GrandUnifiedCrown`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) and Erdős Problem #160
(determining the minimum number of colors `h(N)` needed to color `{0, ..., N - 1}`
without a 2-color 4-term arithmetic progression) both remain **OPEN** worldwide.
Nothing in this module claims a sublinear upper bound `r_k(N) = o(N)`, a new
asymptotic record for `h(N)`, or a resolution of either open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation purely due to five mechanical tactic/syntax error patterns across six sites:
1. Single-line `have he : ... := by omega; rw [he]; ...` semicolon chaining inside
   `natFinSum_split` and inside the `hshift` subproof of `iter99_master_rk_hierarchy_laws`
   (which parsed `; rw [he]` inside `by omega`);
2. Un-beta-reduced indicator lambdas in the `hsub` subproof of
   `iter99_master_rk_hierarchy_laws` causing `omega` to treat
   `(fun x => if (fun i => A (N1 + i)) x = true then 1 else 0)` and
   `(fun i => if A (N1 + i) = true then 1 else 0)` as distinct atoms;
3. Double `rw [Nat.succ_mul, Nat.succ_mul] at hA ⊢` in the `htiling` subproof of
   `iter99_master_rk_hierarchy_laws` where `hA` had only one `Nat.succ _ * _` redex;
4. Single-line `by_cases hq0 : q = 0; · ...; · ...` bullet chaining inside
   `iter99_erdos160_mixed_base_product_lift`;
5. Uninferred exponent metavariable in `Nat.pow_pos (by omega : 0 < a)` inside
   `iter99_universal_exponential_separation_ladder`.

No mathematical defects were found in any of the 4 original theorem statements
(`natFinSum_split`, `iter99_master_rk_hierarchy_laws`,
`iter99_erdos160_mixed_base_product_lift`, and
`iter99_universal_exponential_separation_ladder`). All 4 original theorems are
proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core.
Supplementary theorems establish:
- `cardInt_le`, the arbitrary-`N` Fekete block-tiling corollary
  (`iter99_rk_general_tiling_ub`), and explicit non-vacuity of the Fekete tiling
  hypotheses via `r_3(3) = 2` (`nonvacuity_master_rk_hierarchy_laws`);
- the iterated mixed-base product lift `h(M1^r * M2) <= C1^r * C2`
  (`iter99_erdos160_iterated_mixed_base_product_lift`), the even-modulus cyclic
  obstruction (`erdos160_even_modulus_no_cyclic`), and explicit nontrivial
  non-vacuity via `col5Cyclic` (`M1 = 5, C1 = 4`) and `col9Mod3` (`M2 = 9, C2 = 3`)
  (`col5Cyclic_valid`, `col9Mod3_valid`,
  `nonvacuity_erdos160_mixed_base_product_lift`);
- the standalone integer Bernoulli inequality (`bernoulli_nat_mul_bound`) and
  the all-`n >= (C + 1) * a` tail version of the exponential separation ladder
  (`iter99_exponential_separation_ge`).

**Exact formal boundary:** Despite the "Grand Unified Crown" framing in the draft
prose, this standalone module machine-checks only three elementary reusable
combinatorial/arithmetic laws: (1) monotonicity, shift-invariance, Fekete
subadditivity, and block-tiling for `IsKAPFreeInt`/`cardInt`; (2) the abstract
mixed-base cyclic-times-interval product lift for Erdős #160 (plus the small
explicit witness `(M1 = 5, C1 = 4, M2 = 9, C2 = 3)` demonstrating non-vacuity);
and (3) the elementary integer exponential separation `C * a^n < b^n` for all
`1 <= a < b` and `n >= (C + 1) * a`. It does not embed external cyclic colorings
on `Z/27Z`, does not prove Ellenberg–Gijswijt or Szemerédi-type density bounds,
and does not resolve Erdős Problem #142 or Erdős Problem #160.
-/

namespace Erdos142.Iter99GrandUnifiedCrown


/-! ### Part 1: Master `r_k(N)` Hierarchy & Fekete Subadditivity/Tiling Laws -/


private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  match Nat.lt_or_ge b c with
  | Or.inl hlt => exact hlt
  | Or.inr hge => exact absurd (Nat.mul_le_mul_left a hge) (Nat.not_le_of_gt h)


/-- Finite sum of a `Nat`-valued function over `{0, ..., k - 1}`. -/
def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k


/-- Exact interval splitting law for `natFinSum`. -/
theorem natFinSum_split (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by
    simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f a b]
    omega


/-- `A` contains no nontrivial `k`-term arithmetic progression inside `{0, ..., N - 1}`. -/
def IsKAPFreeInt (N k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + (k - 1) * d < N → (∀ i, i < k → A (x + i * d) = true) → False


/-- Cardinality of `{x < N | A x = true}`. -/
def cardInt (N : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => if A x then 1 else 0) N


/-- Elementary cardinality upper bound `cardInt N A <= N`. -/
theorem cardInt_le (N : Nat) (A : Nat → Bool) : cardInt N A <= N := by
  unfold cardInt
  induction N with
  | zero =>
    simp [natFinSum]
  | succ m ih =>
    simp only [natFinSum]
    cases A m <;> simp <;> omega


/-- **GRAND CROWN THEOREM 1 (ALL FIVE MASTER `r_k(N)` HIERARCHY & FEKETE TILING LAWS)**:
    (1) `k`-monotonicity, (2) prefix `N`-antitonicity, (3) translation invariance,
    (4) Fekete subadditivity `r_k(N1 + N2) <= R1 + R2`, and
    (5) Fekete block tiling `r_k(q * M) <= q * R`. -/
theorem iter99_master_rk_hierarchy_laws :
    (∀ N k1 k2 A, k1 <= k2 → IsKAPFreeInt N k1 A → IsKAPFreeInt N k2 A) ∧
    (∀ N1 N2 k A, N1 <= N2 → IsKAPFreeInt N2 k A → IsKAPFreeInt N1 k A) ∧
    (∀ N t k A, IsKAPFreeInt (t + N) k A → IsKAPFreeInt N k (fun x => A (t + x))) ∧
    (∀ N1 N2 k R1 R2,
      (∀ B, IsKAPFreeInt N1 k B → cardInt N1 B <= R1) →
      (∀ B, IsKAPFreeInt N2 k B → cardInt N2 B <= R2) →
      ∀ A, IsKAPFreeInt (N1 + N2) k A → cardInt (N1 + N2) A <= R1 + R2) ∧
    (∀ M k R, (∀ B, IsKAPFreeInt M k B → cardInt M B <= R) →
      ∀ q A, IsKAPFreeInt (q * M) k A → cardInt (q * M) A <= q * R) := by
  have hk_mono : ∀ N k1 k2 A, k1 <= k2 → IsKAPFreeInt N k1 A → IsKAPFreeInt N k2 A := by
    intro N k1 k2 A hk h1 x d hd hlt hall
    have hm : (k1 - 1) * d <= (k2 - 1) * d := Nat.mul_le_mul_right d (by omega)
    exact h1 x d hd (by omega) (fun i hi => hall i (by omega))
  have hN_mono : ∀ N1 N2 k A, N1 <= N2 → IsKAPFreeInt N2 k A → IsKAPFreeInt N1 k A := by
    intro N1 N2 k A hN h2 x d hd hlt hall
    exact h2 x d hd (by omega) hall
  have hshift : ∀ N t k A, IsKAPFreeInt (t + N) k A → IsKAPFreeInt N k (fun x => A (t + x)) := by
    intro N t k A hA x d hd hlt hall
    apply hA (t + x) d hd (by omega)
    intro i hi
    have he : t + x + i * d = t + (x + i * d) := by omega
    rw [he]
    exact hall i hi
  have hsub : ∀ N1 N2 k R1 R2,
      (∀ B, IsKAPFreeInt N1 k B → cardInt N1 B <= R1) →
      (∀ B, IsKAPFreeInt N2 k B → cardInt N2 B <= R2) →
      ∀ A, IsKAPFreeInt (N1 + N2) k A → cardInt (N1 + N2) A <= R1 + R2 := by
    intro N1 N2 k R1 R2 h1 h2 A hA
    unfold cardInt
    rw [natFinSum_split (fun x => if A x then 1 else 0) N1 N2]
    have c1 : cardInt N1 A <= R1 := h1 A (hN_mono N1 (N1 + N2) k A (by omega) hA)
    have c2 : cardInt N2 (fun i => A (N1 + i)) <= R2 := h2 (fun i => A (N1 + i)) (hshift N2 N1 k A hA)
    unfold cardInt at c1 c2
    dsimp only at c2
    omega
  have htiling : ∀ M k R, (∀ B, IsKAPFreeInt M k B → cardInt M B <= R) →
      ∀ q A, IsKAPFreeInt (q * M) k A → cardInt (q * M) A <= q * R := by
    intro M k R hM q
    induction q with
    | zero =>
      intro A _
      simp [cardInt, natFinSum]
    | succ r ihr =>
      intro A hA
      rw [Nat.succ_mul] at hA
      rw [Nat.succ_mul, Nat.succ_mul]
      exact hsub (r * M) M k (r * R) R ihr hM A hA
  exact ⟨hk_mono, hN_mono, hshift, hsub, htiling⟩


/-- General-`N` Fekete block-tiling corollary for arbitrary `M, N : Nat` (not restricted
    to multiples of `M`): `cardInt N A <= (N / M) * R + N % M`. -/
theorem iter99_rk_general_tiling_ub (M k R : Nat)
    (hbound : ∀ B, IsKAPFreeInt M k B → cardInt M B <= R)
    (N : Nat) (A : Nat → Bool) (hA : IsKAPFreeInt N k A) :
    cardInt N A <= (N / M) * R + N % M := by
  have ⟨_, _, _, hsub, htiling⟩ := iter99_master_rk_hierarchy_laws
  have hdiv : (N / M) * M + N % M = N := by
    have h := Nat.div_add_mod N M
    rw [Nat.mul_comm] at h
    exact h
  have hA' : IsKAPFreeInt ((N / M) * M + N % M) k A := by
    rw [hdiv]
    exact hA
  have h1 : ∀ B, IsKAPFreeInt ((N / M) * M) k B → cardInt ((N / M) * M) B <= (N / M) * R :=
    htiling M k R hbound (N / M)
  have h2 : ∀ B, IsKAPFreeInt (N % M) k B → cardInt (N % M) B <= N % M :=
    fun B _ => cardInt_le (N % M) B
  have hres := hsub ((N / M) * M) (N % M) k ((N / M) * R) (N % M) h1 h2 A hA'
  rw [hdiv] at hres
  exact hres


/-- Explicit non-vacuity of the Fekete subadditivity and tiling hypotheses via the
    sharp base case `r_3(3) = 2`: `{0, 1}` is 3-AP-free on `{0, 1, 2}` of size 2,
    every 3-AP-free subset of `{0, 1, 2}` has size `<= 2`, and Fekete tiling yields
    `cardInt (q * 3) A <= q * 2` for every `q : Nat`. -/
theorem nonvacuity_master_rk_hierarchy_laws :
    (∃ A : Nat → Bool, IsKAPFreeInt 3 3 A ∧ cardInt 3 A = 2) ∧
    (∀ B, IsKAPFreeInt 3 3 B → cardInt 3 B <= 2) ∧
    (∀ q A, IsKAPFreeInt (q * 3) 3 A → cardInt (q * 3) A <= q * 2) := by
  have hwit : IsKAPFreeInt 3 3 (fun x => decide (x < 2)) ∧
      cardInt 3 (fun x => decide (x < 2)) = 2 := by
    refine ⟨?_, ?_⟩
    · intro x d hd hlt hall
      have h2 := hall 2 (by omega)
      simp only [decide_eq_true_eq] at h2
      omega
    · decide
  have hub : ∀ B, IsKAPFreeInt 3 3 B → cardInt 3 B <= 2 := by
    intro B hB
    have hnotall : ¬ (B 0 = true ∧ B 1 = true ∧ B 2 = true) := by
      intro ⟨h0, h1, h2⟩
      apply hB 0 1 (by omega) (by omega)
      intro i hi
      cases i with
      | zero => exact h0
      | succ i1 =>
        cases i1 with
        | zero => exact h1
        | succ i2 =>
          cases i2 with
          | zero => exact h2
          | succ _ => omega
    unfold cardInt
    simp only [natFinSum]
    cases h0 : B 0 <;> cases h1 : B 1 <;> cases h2 : B 2 <;> simp_all
  have htiling := iter99_master_rk_hierarchy_laws.2.2.2.2 3 3 2 hub
  exact ⟨⟨fun x => decide (x < 2), hwit⟩, hub, htiling⟩


/-! ### Part 2: Mixed-Base Submultiplicative Product Lift for Erdős #160 (`h(M1 * M2) <= C1 * C2`) -/


/-- Interval Erdős #160 property: no nontrivial 4-AP in `{0, ..., N - 1}` is 2-colored by `col`. -/
def HasNo2Color4AP (N : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, 0 < d → x + 3 * d < N →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col (x + i * d) = c1 ∨ col (x + i * d) = c2)


/-- Cyclic Erdős #160 property: no nonzero step `d` in `Z / M Z` produces a 2-colored 4-AP. -/
def HasNo2ColorCyclic4AP (M : Nat) (col : Nat → Nat) : Prop :=
  ∀ x d, x < M → 0 < d → d < M →
    ¬ (∃ c1 c2, ∀ i, i < 4 → col ((x + i * d) % M) = c1 ∨ col ((x + i * d) % M) = c2)


/-- **GRAND CROWN THEOREM 2 (MIXED-BASE ERDŐS #160 SUBMULTIPLICATIVE PRODUCT LIFT: `h(M1 * M2) <= C1 * C2`)**:
    Given ANY strict cyclic `C1`-coloring `col1` of `Z/M1Z` AND ANY interval `C2`-coloring `col2` of `{0..M2-1}`,
    the mixed-base product coloring `col(x) := col1 (x % M1) + C1 * col2 (x / M1)` uses `C1 * C2` colors
    on `{0 .. M1 * M2 - 1}` and has ZERO 2-color 4-APs. -/
theorem iter99_erdos160_mixed_base_product_lift (M1 M2 C1 C2 : Nat) (hM1 : 1 <= M1) (hC1 : 1 <= C1)
    (col1 col2 : Nat → Nat)
    (hv1 : ∀ u, u < M1 → col1 u < C1) (hcyc1 : HasNo2ColorCyclic4AP M1 col1)
    (hv2 : ∀ v, v < M2 → col2 v < C2) (hint2 : HasNo2Color4AP M2 col2) :
    let col : Nat → Nat := fun x => col1 (x % M1) + C1 * col2 (x / M1)
    (∀ x, x < M1 * M2 → col x < C1 * C2) ∧ HasNo2Color4AP (M1 * M2) col := by
  intro col
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold col
    have h0 := hv1 (x % M1) (Nat.mod_lt x (by omega))
    have hq_lt : x / M1 < M2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hx)
    have h1 := hv2 (x / M1) hq_lt
    have hm : col2 (x / M1) * C1 + C1 <= C2 * C1 := by
      have hle := Nat.mul_le_mul_right C1 (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at hle
      exact hle
    rw [Nat.mul_comm C1 (col2 (x / M1)), Nat.mul_comm C1 C2]
    omega
  · intro x d hd hlt ⟨c1, c2, h2⟩
    by_cases hdiv : d % M1 = 0
    · let q := d / M1
      have hd_eq : d = M1 * q := by
        have hdm := Nat.div_add_mod d M1
        rw [hdiv, Nat.add_zero] at hdm
        exact hdm.symm
      have hq_pos : 0 < q := by
        by_cases hq0 : q = 0
        · rw [hq0, Nat.mul_zero] at hd_eq
          omega
        · exact Nat.pos_of_ne_zero hq0
      have hq_lt : x / M1 + 3 * q < M2 := by
        have h1 : M1 * (x / M1 + 3 * q) <= x + 3 * d := by
          have hxm := Nat.div_add_mod x M1
          have h3q : M1 * (3 * q) = 3 * (M1 * q) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M1 3, Nat.mul_assoc]
          rw [Nat.mul_add, h3q, ← hd_eq]
          omega
        exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hlt)
      apply hint2 (x / M1) q hq_pos hq_lt
      refine ⟨c1 / C1, c2 / C1, fun i hi => ?_⟩
      have hdiv_step : (x + i * d) / M1 = x / M1 + i * q := by
        have hassoc : i * (M1 * q) = M1 * (i * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm i M1, Nat.mul_assoc]
        rw [hd_eq, hassoc, Nat.add_mul_div_left _ _ (by omega)]
      have hdiv_col : ∀ y, col y / C1 = col2 (y / M1) := fun y => by
        unfold col
        have hb := hv1 (y % M1) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [← hdiv_step, ← hdiv_col (x + i * d)]
      cases h2 i hi with
      | inl e1 =>
        left
        rw [e1]
      | inr e2 =>
        right
        rw [e2]
    · apply hcyc1 (x % M1) (d % M1) (Nat.mod_lt x (by omega)) (by omega) (Nat.mod_lt d (by omega))
      refine ⟨c1 % C1, c2 % C1, fun i hi => ?_⟩
      have hmod_step : (x % M1 + i * (d % M1)) % M1 = (x + i * d) % M1 := by
        rw [Nat.add_mod (x % M1), Nat.mod_mod, Nat.mul_mod i (d % M1), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hmod_col : ∀ y, col y % C1 = col1 (y % M1) := fun y => by
        unfold col
        have hb := hv1 (y % M1) (Nat.mod_lt y (by omega))
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      rw [hmod_step, ← hmod_col (x + i * d)]
      cases h2 i hi with
      | inl e1 =>
        left
        rw [e1]
      | inr e2 =>
        right
        rw [e2]


/-- Iterated mixed-base product lift: repeatedly lifting an interval `C2`-coloring of `{0..M2-1}`
    by a cyclic `C1`-coloring of `Z / M1 Z` gives `h(M1 ^ r * M2) <= C1 ^ r * C2` for all `r : Nat`. -/
theorem iter99_erdos160_iterated_mixed_base_product_lift (M1 M2 C1 C2 : Nat)
    (hM1 : 1 <= M1) (hC1 : 1 <= C1) (col1 col2 : Nat → Nat)
    (hv1 : ∀ u, u < M1 → col1 u < C1) (hcyc1 : HasNo2ColorCyclic4AP M1 col1)
    (hv2 : ∀ v, v < M2 → col2 v < C2) (hint2 : HasNo2Color4AP M2 col2) :
    ∀ r : Nat, ∃ col : Nat → Nat,
      (∀ x, x < M1 ^ r * M2 → col x < C1 ^ r * C2) ∧ HasNo2Color4AP (M1 ^ r * M2) col := by
  intro r
  induction r with
  | zero =>
    refine ⟨col2, ?_, ?_⟩
    · intro x hx
      simp only [Nat.pow_zero, Nat.one_mul] at hx ⊢
      exact hv2 x hx
    · simp only [Nat.pow_zero, Nat.one_mul]
      exact hint2
  | succ k ih =>
    rcases ih with ⟨colk, hvk, hfreek⟩
    have hstep := iter99_erdos160_mixed_base_product_lift M1 (M1 ^ k * M2) C1 (C1 ^ k * C2)
      hM1 hC1 col1 colk hv1 hcyc1 hvk hfreek
    have hM_eq : M1 * (M1 ^ k * M2) = M1 ^ (k + 1) * M2 := by
      rw [Nat.pow_succ, Nat.mul_comm (M1 ^ k) M1, Nat.mul_assoc]
    have hC_eq : C1 * (C1 ^ k * C2) = C1 ^ (k + 1) * C2 := by
      rw [Nat.pow_succ, Nat.mul_comm (C1 ^ k) C1, Nat.mul_assoc]
    refine ⟨fun x => col1 (x % M1) + C1 * colk (x / M1), ?_, ?_⟩
    · intro x hx
      rw [← hM_eq] at hx
      rw [← hC_eq]
      exact hstep.1 x hx
    · rw [← hM_eq]
      exact hstep.2


/-- Domain boundary for cyclic factors in `iter99_erdos160_mixed_base_product_lift`:
    no even modulus `2 * k` (`k >= 1`) admits a `HasNo2ColorCyclic4AP` coloring,
    because step `d = k` alternates between `0` and `k` modulo `2 * k`. -/
theorem erdos160_even_modulus_no_cyclic (k : Nat) (hk : 1 <= k) (col : Nat → Nat) :
    ¬ HasNo2ColorCyclic4AP (2 * k) col := by
  intro hcyc
  apply hcyc 0 k (by omega) (by omega) (by omega)
  refine ⟨col 0, col k, fun i hi => ?_⟩
  cases i with
  | zero =>
    left
    simp
  | succ i1 =>
    cases i1 with
    | zero =>
      right
      simp [Nat.mod_eq_of_lt (by omega : k < 2 * k)]
    | succ i2 =>
      cases i2 with
      | zero =>
        left
        have he : 0 + 2 * k = 2 * k := by omega
        rw [he, Nat.mod_self]
      | succ i3 =>
        cases i3 with
        | zero =>
          right
          have he : 0 + 3 * k = k + 2 * k := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k < 2 * k)]
        | succ _ =>
          omega


/-- Explicit nontrivial 4-coloring of `Z / 5 Z` (`[0, 0, 1, 2, 3]`) for non-vacuity. -/
def col5Cyclic (u : Nat) : Nat :=
  if u = 0 then 0 else u - 1


/-- Explicit tight 3-coloring of `{0, ..., 8}` (`v |-> v % 3`) for non-vacuity. -/
def col9Mod3 (v : Nat) : Nat :=
  v % 3


/-- `col5Cyclic` uses 4 colors on `Z / 5 Z` and avoids all 2-color cyclic 4-APs. -/
theorem col5Cyclic_valid :
    (∀ u, u < 5 → col5Cyclic u < 4) ∧ HasNo2ColorCyclic4AP 5 col5Cyclic := by
  refine ⟨?_, ?_⟩
  · intro u hu
    unfold col5Cyclic
    split <;> omega
  · intro x d hx hd_pos hd_lt ⟨c1, c2, h2⟩
    have h3 : ∀ u s : Fin 5, 0 < s.val →
        let a0 := col5Cyclic (u.val % 5)
        let a1 := col5Cyclic ((u.val + s.val) % 5)
        let a2 := col5Cyclic ((u.val + 2 * s.val) % 5)
        let a3 := col5Cyclic ((u.val + 3 * s.val) % 5)
        (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2) ∨
        (a0 ≠ a1 ∧ a0 ≠ a3 ∧ a1 ≠ a3) ∨
        (a0 ≠ a2 ∧ a0 ≠ a3 ∧ a2 ≠ a3) ∨
        (a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3) := by
      decide
    have hdist := h3 ⟨x, hx⟩ ⟨d, hd_lt⟩ hd_pos
    dsimp only at hdist
    have h0 := h2 0 (by omega)
    have h1 := h2 1 (by omega)
    have h2' := h2 2 (by omega)
    have h3' := h2 3 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2' h3'
    omega


/-- `col9Mod3` uses 3 colors on `{0, ..., 8}` and avoids all 2-color 4-APs. -/
theorem col9Mod3_valid :
    (∀ v, v < 9 → col9Mod3 v < 3) ∧ HasNo2Color4AP 9 col9Mod3 := by
  refine ⟨?_, ?_⟩
  · intro v _
    unfold col9Mod3
    exact Nat.mod_lt v (by omega)
  · intro x d hd hlt ⟨c1, c2, h2⟩
    have h0 := h2 0 (by omega)
    have h1 := h2 1 (by omega)
    have h2' := h2 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, col9Mod3] at h0 h1 h2'
    omega


/-- Explicit nontrivial non-vacuity of `iter99_erdos160_mixed_base_product_lift` and its
    iterated corollary: `(M1 = 5, C1 = 4, M2 = 9, C2 = 3)` satisfies all hypotheses with
    strict compressions `1 < C1 < M1` and `1 < C2 < M2`, yielding an infinite mixed-base
    family `h(5 ^ r * 9) <= 4 ^ r * 3` for every `r : Nat`. -/
theorem nonvacuity_erdos160_mixed_base_product_lift :
    (∃ M1 M2 C1 C2 col1 col2,
      1 < C1 ∧ C1 < M1 ∧ 1 < C2 ∧ C2 < M2 ∧
      (∀ u, u < M1 → col1 u < C1) ∧ HasNo2ColorCyclic4AP M1 col1 ∧
      (∀ v, v < M2 → col2 v < C2) ∧ HasNo2Color4AP M2 col2) ∧
    (∀ r : Nat, ∃ col : Nat → Nat,
      (∀ x, x < 5 ^ r * 9 → col x < 4 ^ r * 3) ∧ HasNo2Color4AP (5 ^ r * 9) col) := by
  refine ⟨⟨5, 9, 4, 3, col5Cyclic, col9Mod3, by omega, by omega, by omega, by omega,
    col5Cyclic_valid.1, col5Cyclic_valid.2, col9Mod3_valid.1, col9Mod3_valid.2⟩, ?_⟩
  exact iter99_erdos160_iterated_mixed_base_product_lift 5 9 4 3 (by omega) (by omega)
    col5Cyclic col9Mod3 col5Cyclic_valid.1 col5Cyclic_valid.2 col9Mod3_valid.1 col9Mod3_valid.2


/-! ### Part 3: Universal Exponential Separation Ladder (`∀ C a b, 1 <= a < b → ∃ n, C * a^n < b^n`) -/


/-- Integer Bernoulli lower bound `(a + n) * a ^ n <= a * (a + 1) ^ n` valid for all `a, n : Nat`. -/
theorem bernoulli_nat_mul_bound (a : Nat) :
    ∀ n : Nat, (a + n) * a ^ n <= a * (a + 1) ^ n
  | 0 => by
    simp
  | k + 1 => by
    have ih := bernoulli_nat_mul_bound a k
    rw [Nat.pow_succ a k, Nat.pow_succ (a + 1) k]
    have h1 := Nat.mul_le_mul_right (a + 1) ih
    have hL : (a + (k + 1)) * (a ^ k * a) <= (a + k) * a ^ k * (a + 1) := by
      have e1 : (a + k) * a ^ k * (a + 1) = (a + k) * (a ^ k * a) + (a + k) * a ^ k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      have e2 : (a + (k + 1)) * (a ^ k * a) = (a + k) * (a ^ k * a) + a * a ^ k := by
        rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a ^ k) a]
      have hle : a * a ^ k <= (a + k) * a ^ k := Nat.mul_le_mul_right (a ^ k) (by omega)
      omega
    have hR : a * (a + 1) ^ k * (a + 1) = a * ((a + 1) ^ k * (a + 1)) :=
      Nat.mul_assoc a ((a + 1) ^ k) (a + 1)
    rw [hR] at h1
    exact Nat.le_trans hL h1


/-- Explicit threshold and tail version of the exponential separation ladder:
    for all `1 <= a < b` and EVERY `n >= (C + 1) * a`, `C * a ^ n < b ^ n`. -/
theorem iter99_exponential_separation_ge (C a b n : Nat) (ha : 1 <= a) (hab : a < b)
    (hn : (C + 1) * a <= n) : C * a ^ n < b ^ n := by
  have h1 := bernoulli_nat_mul_bound a n
  have h2 : a * (a + 1) ^ n <= a * b ^ n :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) n)
  have h3 : a * (C * a ^ n) < (a + n) * a ^ n := by
    have hlt : a * C < a + n := by
      have hmul : a * C + a = (C + 1) * a := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C a]
      omega
    have hpow : 0 < a ^ n := Nat.pow_pos (n := n) (by omega : 0 < a)
    have hlt2 := Nat.mul_lt_mul_of_pos_right hlt hpow
    have e1 : a * C * a ^ n = a * (C * a ^ n) := Nat.mul_assoc a C (a ^ n)
    rw [e1] at hlt2
    exact hlt2
  exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h3 (Nat.le_trans h1 h2))


/-- **GRAND CROWN THEOREM 3 (UNIVERSAL EXPONENTIAL SEPARATION LADDER)**:
    For EVERY constant `C : Nat` and EVERY `1 <= a < b`, there EXISTS `n : Nat` with `C * a^n < b^n`. -/
theorem iter99_universal_exponential_separation_ladder (C a b : Nat) (ha : 1 <= a) (hab : a < b) :
    ∃ n : Nat, C * a ^ n < b ^ n :=
  ⟨(C + 1) * a, iter99_exponential_separation_ge C a b ((C + 1) * a) ha hab (Nat.le_refl _)⟩


end Erdos142.Iter99GrandUnifiedCrown
