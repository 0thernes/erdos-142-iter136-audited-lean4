set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M077 — Prime-Block Mixed van der Waerden Bounds, Cameron–Erdős Sum-Free Families, and Bounded-Coefficient Polynomial Root-Free Certificates

- **Original atlas filename:** `M20_M26_MixedVdW_LeeYang_Core.lean`
- **Namespace:** `Erdos142.M20M26MixedVdWLeeYang`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** All 11 original Lean theorem statements in the raw
draft are mathematically true and non-vacuous; every original definition and theorem
signature is preserved verbatim without weakening in standalone zero-import Lean 4.36.0
Core. The raw draft failed Lean 4.36.0 compilation with 8 purely syntactic/tactic errors:
(1) `prime_mod_hits_all_residues` rewrote `Nat.add_mod x` after `x` had already been
reduced to `x % p`;
(2) `mrst_mixed_vdw_prime_block_lb` passed `hall 0 _` to `of_decide_eq_true` without
simplifying `x + 0 * d` or unfolding `primeBlockCol`;
(3) `mrst_mixed_vdw_prime_block_lb` chained `; · omega` on the same line after
`by_cases ...; · rw [h0'] at this; omega`;
(4) `mrst_mixed_vdw_prime_block_lb` rewrote `← Nat.mul_mod (d % p) inv` without
reducing `d % p % p`;
(5) `int_pow_le_pow` executed `clear hab` before establishing `0 <= b ^ k`;
(6) `leeyang_indep_poly_root_free_disk` (`hshift`) unfolded two steps of `intFinSum`
before `rw [ih]`;
(7) `leeyang_indep_poly_root_free_disk` (`htele`, base case) left `0 = M - M ^ 1`; and
(8) `leeyang_indep_poly_root_free_disk` (`hneg`) inducted on `D` while `D` also
appeared inside the summand exponent `r ^ (D - (i + 1))`.

**Exact formal boundary & prose/completeness clarifications:**
1. **Part 1 (`M20`, Mixed van der Waerden & `w_2(3; 3) = 9`):** While the raw formal
   theorem `mrst_mixed_vdw_prime_block_lb` is true for all `2 <= p, 2 <= b` and
   invertible nonzero residues mod `p`, the raw headline prose overstated its witness
   scope as proving `w_2(p; b) > p * (b - 1)` for *all* primes `p` and *all* `b >= 2`.
   In fact, `mrst_mixed_vdw_prime_block_lb` omitted the `d % p = 0` case for `false`,
   and `primeBlockCol p` avoids all `p`-term `false`-APs on `{0 .. p * (b - 1) - 1}`
   if and only if `b <= p`. This audited module closes both sides explicitly:
   `mrst_mixed_vdw_prime_block_full` proves the complete two-color lower bound
   `¬ HasMonoAP (p * (b - 1)) b (primeBlockCol p) true ∧ ¬ HasMonoAP (p * (b - 1)) p (primeBlockCol p) false`
   for all primes `p` and `2 <= b <= p`, while `primeBlockCol_has_false_ap_when_p_lt_b`
   proves that whenever `2 <= p < b`, `primeBlockCol p` contains the explicit `p`-term
   `false`-AP `(x = 0, d = p)` inside `{0 .. p * (b - 1) - 1}`. For `(3, 3)`, we verify
   the original 8-point witness `mrst_vdw_exact_3_3_witness8`, lift it to `HasMonoAP`,
   and prove the matching universal upper bound `vdw_3_3_upper_bound_9`, establishing
   the exact classical van der Waerden number `w_2(3; 3) = 9` (`vdw_3_3_exact_eq_9`).
2. **Part 2 (`M26`, Cameron–Erdős Sum-Free Families):** Proves both original family
   theorems verbatim (`cameron_erdos_odd_sumfree_family` and
   `cameron_erdos_upper_half_sumfree_family`), extends the upper-half argument to the
   odd endpoint `{m + 1 .. 2 * m + 1}`, supplies explicit non-empty witnesses, and
   machine-checks the exact support-set cardinalities `(N + 1) / 2` and `m` justifying
   the `2^{(N+1)/2}` and `2^m` subset counts.
3. **Part 3 (`M26`, Elementary Geometric-Series Root-Free Interval Certificate):**
   Proves `leeyang_indep_poly_root_free_disk` verbatim. Note honestly that the theorem
   proves positivity of the cleared-denominator real evaluation `r^D * P(-1/r)` via the
   elementary geometric-series triangle bound `∑_{k=1}^D (M/r)^k < 1` rather than the
   complex Lee–Yang circle theorem or cluster expansion. We further strengthen it to
   the sharp boundary `2 * M <= r` (`M^D <= scaledPolyNeg D c r`,
   `leeyang_indep_poly_boundary_bound`) and to arbitrary negative rationals
   `-p / q ∈ [-1 / (2 * M), 0]` (`leeyang_indep_poly_root_free_neg_rat`), together with
   a concrete non-vacuity witness (`nonvacuity_leeyang_indep_poly_root_free_disk`).
-/

namespace Erdos142.M20M26MixedVdWLeeYang


/-! ============================================================================
    PART 1: PRIME-BLOCK MIXED VAN DER WAERDEN LOWER BOUND & EXACT `w_2(3; 3) = 9`
    ============================================================================ -/


/-- Existence of a monochromatic `len`-term arithmetic progression of color `target`
    inside `{0, ..., N - 1}` with positive common difference `d > 0`. -/
def HasMonoAP (N len : Nat) (col : Nat → Bool) (target : Bool) : Prop :=
  ∃ x d, 0 < d ∧ x + (len - 1) * d < N ∧ ∀ i, i < len → col (x + i * d) = target


/-- Prime-block 2-coloring on `{0, ..., p * (b - 1) - 1}`: `true` iff `x % p = p - 1`. -/
def primeBlockCol (p x : Nat) : Bool := decide (x % p = p - 1)


/-- If `d` is invertible modulo `p >= 2`, then any arithmetic progression `x + i * d`
    (`0 <= i < p`) hits every residue class `target < p` modulo `p`. -/
theorem prime_mod_hits_all_residues (p : Nat) (hp : 2 <= p) (d : Nat)
    (hcop : ∃ inv, (d * inv) % p = 1) (x target : Nat) (ht : target < p) :
    ∃ i, i < p ∧ (x + i * d) % p = target := by
  match hcop with
  | ⟨inv, hinv⟩ =>
    let r := (target + (p - x % p)) % p
    let i := (inv * r) % p
    refine ⟨i, Nat.mod_lt _ (by omega), ?_⟩
    have hmul : (i * d) % p = r := by
      unfold i
      rw [Nat.mul_mod ((inv * r) % p), Nat.mod_mod, ← Nat.mul_mod]
      have ha : (inv * r) * d = (d * inv) * r := by grind
      rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    rw [Nat.add_mod, hmul]
    unfold r
    rw [← Nat.add_mod]
    have hx := Nat.mod_lt x (by omega : 0 < p)
    have hdiv := Nat.div_add_mod x p
    have he : x + (target + (p - x % p)) = target + (x / p + 1) * p := by grind
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]


/-- **ORIGINAL M20 THEOREM 1 (PRIME-BLOCK LOWER BOUND CORE, VERBATIM):**
    Under `primeBlockCol p` on `{0, ..., p * (b - 1) - 1}` (`2 <= p`, `2 <= b`, every
    nonzero residue mod `p` invertible):
      * there is NO `b`-term AP of color `true` (of any positive step `d > 0`), and
      * every progression of positive step `d` with `d % p ≠ 0` hits a `true` element
        within its first `p` terms. -/
theorem mrst_mixed_vdw_prime_block_lb (p b : Nat) (hp : 2 <= p) (hb : 2 <= b)
    (hprime : ∀ r, 0 < r → r < p → ∃ inv, (r * inv) % p = 1) :
    ¬ HasMonoAP (p * (b - 1)) b (primeBlockCol p) true ∧
    (∀ x d, 0 < d → d % p ≠ 0 → ∃ i, i < p ∧ primeBlockCol p (x + i * d) = true) := by
  constructor
  · intro ⟨x, d, hd_pos, hlt, hall⟩
    have h0_raw : primeBlockCol p x = true := by
      have h := hall 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h
      exact h
    have h0 : x % p = p - 1 := by
      unfold primeBlockCol at h0_raw
      exact of_decide_eq_true h0_raw
    have h1_raw : primeBlockCol p (x + d) = true := by
      have h := hall 1 (by omega)
      simp only [Nat.one_mul] at h
      exact h
    have h1 : (x + d) % p = p - 1 := by
      unfold primeBlockCol at h1_raw
      exact of_decide_eq_true h1_raw
    have hd_mod0 : d % p = 0 := by
      rw [Nat.add_mod, h0] at h1
      have hdm := Nat.mod_lt d (by omega : 0 < p)
      by_cases h0d : d % p = 0
      · exact h0d
      · have hwrap : (p - 1 + d % p) % p = d % p - 1 := by
          have he : p - 1 + d % p = (d % p - 1) + p := by omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hwrap] at h1
        omega
    have hd_ge : p <= d := by
      have hdiv := Nat.div_add_mod d p
      rw [hd_mod0, Nat.add_zero] at hdiv
      have hq : 1 <= d / p := by
        match h : d / p with
        | 0 =>
          rw [h, Nat.mul_zero] at hdiv
          omega
        | k + 1 => exact Nat.succ_le_succ (Nat.zero_le k)
      have hmul := Nat.mul_le_mul_left p hq
      simp only [Nat.mul_one] at hmul
      omega
    have hx_ge : p - 1 <= x := by
      have hdiv := Nat.div_add_mod x p
      rw [h0] at hdiv
      omega
    have hmul : (b - 1) * p <= (b - 1) * d := Nat.mul_le_mul_left (b - 1) hd_ge
    rw [Nat.mul_comm] at hmul
    omega
  · intro x d _ hndiv
    have hcop : ∃ inv, (d * inv) % p = 1 := by
      match hprime (d % p) (by omega) (Nat.mod_lt d (by omega)) with
      | ⟨inv, hinv⟩ =>
        refine ⟨inv, ?_⟩
        rw [Nat.mul_mod d inv, ← Nat.mod_mod d p, ← Nat.mul_mod (d % p) inv]
        exact hinv
    match prime_mod_hits_all_residues p hp d hcop x (p - 1) (by omega) with
    | ⟨i, hi, hhit⟩ =>
      exact ⟨i, hi, by unfold primeBlockCol; exact decide_eq_true hhit⟩


/-- **COMPLETE MIXED VAN DER WAERDEN LOWER BOUND (`w_2(p; b) > p * (b - 1)` FOR PRIME `p`, `2 <= b <= p`):**
    Closes the `d % p = 0` case omitted in the raw formal statement: when `b <= p`,
    `primeBlockCol p` on `{0, ..., p * (b - 1) - 1}` avoids BOTH `b`-term `true`-APs
    AND all `p`-term `false`-APs. -/
theorem mrst_mixed_vdw_prime_block_full (p b : Nat) (hp : 2 <= p) (hb : 2 <= b) (hbp : b <= p)
    (hprime : ∀ r, 0 < r → r < p → ∃ inv, (r * inv) % p = 1) :
    ¬ HasMonoAP (p * (b - 1)) b (primeBlockCol p) true ∧
    ¬ HasMonoAP (p * (b - 1)) p (primeBlockCol p) false := by
  have hcore := mrst_mixed_vdw_prime_block_lb p b hp hb hprime
  refine ⟨hcore.1, ?_⟩
  intro ⟨x, d, hd_pos, hlt, hall⟩
  by_cases hdiv : d % p = 0
  · have hd_ge : p <= d := by
      have hdm := Nat.div_add_mod d p
      rw [hdiv, Nat.add_zero] at hdm
      have hq : 1 <= d / p := by
        match h : d / p with
        | 0 =>
          rw [h, Nat.mul_zero] at hdm
          omega
        | k + 1 => exact Nat.succ_le_succ (Nat.zero_le k)
      have hmul := Nat.mul_le_mul_left p hq
      simp only [Nat.mul_one] at hmul
      omega
    have h1 : p * (b - 1) <= p * (p - 1) := Nat.mul_le_mul_left p (by omega)
    have h2 : (p - 1) * p <= (p - 1) * d := Nat.mul_le_mul_left (p - 1) hd_ge
    rw [Nat.mul_comm p (p - 1)] at h1
    omega
  · match hcore.2 x d hd_pos hdiv with
    | ⟨i, hi, htrue⟩ =>
      have hfalse := hall i hi
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse


/-- **EXACT BOUNDARY FOR `primeBlockCol p` (`p < b`):**
    Whenever `2 <= p < b`, `primeBlockCol p` on `{0, ..., p * (b - 1) - 1}` DOES contain
    a `p`-term monochromatic `false`-AP (`x = 0, d = p`), demonstrating that `b <= p` is
    both necessary and sufficient for `primeBlockCol p` to witness `w_2(p; b) > p * (b - 1)`. -/
theorem primeBlockCol_has_false_ap_when_p_lt_b (p b : Nat) (hp : 2 <= p) (hpb : p < b) :
    HasMonoAP (p * (b - 1)) p (primeBlockCol p) false := by
  refine ⟨0, p, by omega, ?_, ?_⟩
  · have hlt : p - 1 < b - 1 := by omega
    have hmul : p * (p - 1) < p * (b - 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    rw [Nat.zero_add, Nat.mul_comm]
    exact hmul
  · intro i _
    unfold primeBlockCol
    rw [Nat.zero_add, Nat.mul_mod_left]
    exact decide_eq_false (by omega)


/-- Non-vacuity witness for `mrst_mixed_vdw_prime_block_lb` and
    `mrst_mixed_vdw_prime_block_full` at prime `p = 5`, `b = 3` (`w_2(5; 3) > 10`). -/
theorem nonvacuity_mrst_mixed_vdw_prime_block :
    ∃ p b : Nat, 2 <= p ∧ 2 <= b ∧ b <= p ∧
      (∀ r, 0 < r → r < p → ∃ inv, (r * inv) % p = 1) ∧
      ¬ HasMonoAP (p * (b - 1)) b (primeBlockCol p) true ∧
      ¬ HasMonoAP (p * (b - 1)) p (primeBlockCol p) false := by
  have hprime5 : ∀ r, 0 < r → r < 5 → ∃ inv, (r * inv) % 5 = 1 := by
    intro r hr1 hr2
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
  have hfull := mrst_mixed_vdw_prime_block_full 5 3 (by omega) (by omega) (by omega) hprime5
  exact ⟨5, 3, by omega, by omega, by omega, hprime5, hfull.1, hfull.2⟩


/-- **ORIGINAL M20 THEOREM 2 (EXACT MACHINE-CHECKED `w_2(3; 3) > 8` WITNESS, VERBATIM):** -/
def vdw33Witness8 (x : Nat) : Bool := x == 2 || x == 3 || x == 6 || x == 7


theorem mrst_vdw_exact_3_3_witness8 :
    ∀ x d : Fin 8, 0 < d.val → x.val + 2 * d.val < 8 →
      ¬ (vdw33Witness8 x.val = vdw33Witness8 (x.val + d.val) ∧
         vdw33Witness8 x.val = vdw33Witness8 (x.val + 2 * d.val)) := by decide


/-- Lift `mrst_vdw_exact_3_3_witness8` directly into the `HasMonoAP` interface. -/
theorem mrst_vdw_3_3_witness8_no_mono_ap :
    ¬ HasMonoAP 8 3 vdw33Witness8 true ∧ ¬ HasMonoAP 8 3 vdw33Witness8 false := by
  have haux : ∀ target : Bool, ¬ HasMonoAP 8 3 vdw33Witness8 target := by
    intro target ⟨x, d, hd_pos, hlt, hall⟩
    have hx8 : x < 8 := by omega
    have hd8 : d < 8 := by omega
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    exact mrst_vdw_exact_3_3_witness8 ⟨x, hx8⟩ ⟨d, hd8⟩ hd_pos hlt
      ⟨h0.trans h1.symm, h0.trans h2.symm⟩
  exact ⟨haux true, haux false⟩


/-- Exhaustive boolean detector for monochromatic 3-APs inside `{0, ..., 8}`
    (all 16 non-trivial 3-term arithmetic progressions on 9 points). -/
def hasMono3AP9Bool (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  (b0 == b1 && b1 == b2) || (b1 == b2 && b2 == b3) || (b2 == b3 && b3 == b4) ||
  (b3 == b4 && b4 == b5) || (b4 == b5 && b5 == b6) || (b5 == b6 && b6 == b7) ||
  (b6 == b7 && b7 == b8) ||
  (b0 == b2 && b2 == b4) || (b1 == b3 && b3 == b5) || (b2 == b4 && b4 == b6) ||
  (b3 == b5 && b5 == b7) || (b4 == b6 && b6 == b8) ||
  (b0 == b3 && b3 == b6) || (b1 == b4 && b4 == b7) || (b2 == b5 && b5 == b8) ||
  (b0 == b4 && b4 == b8)


private theorem hasMono3AP9Bool_always_true :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      hasMono3AP9Bool b0 b1 b2 b3 b4 b5 b6 b7 b8 = true := by decide


private theorem mono3_of_eq (col : Nat → Bool) (x d : Nat) (hd : 0 < d)
    (hlt : x + 2 * d < 9)
    (h1 : col x = col (x + d)) (h2 : col (x + d) = col (x + 2 * d)) :
    HasMonoAP 9 3 col true ∨ HasMonoAP 9 3 col false := by
  have hmk : ∀ (t : Bool), col x = t → HasMonoAP 9 3 col t := by
    intro t ht
    refine ⟨x, d, hd, hlt, ?_⟩
    intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero]
      exact ht
    · simp only [Nat.one_mul]
      exact h1.symm.trans ht
    · exact h2.symm.trans (h1.symm.trans ht)
  cases hx : col x
  · exact Or.inr (hmk false hx)
  · exact Or.inl (hmk true hx)


/-- **MATCHING UNIVERSAL UPPER BOUND `w_2(3; 3) <= 9`:**
    Every 2-coloring of `{0, ..., 8}` contains a monochromatic 3-term arithmetic
    progression. -/
theorem vdw_3_3_upper_bound_9 (col : Nat → Bool) :
    HasMonoAP 9 3 col true ∨ HasMonoAP 9 3 col false := by
  have hall := hasMono3AP9Bool_always_true
    (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8)
  unfold hasMono3AP9Bool at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with
    (((((((((((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
      ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
      ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · exact mono3_of_eq col 0 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 1 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 2 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 3 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 4 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 5 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 6 1 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 0 2 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 1 2 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 2 2 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 3 2 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 4 2 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 0 3 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 1 3 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 2 3 (by omega) (by omega) h1 h2
  · exact mono3_of_eq col 0 4 (by omega) (by omega) h1 h2


/-- **EXACT TWO-SIDED VAN DER WAERDEN THEOREM `w_2(3; 3) = 9`:**
    There exists a 2-coloring of `{0, ..., 7}` avoiding monochromatic 3-APs, and every
    2-coloring of `{0, ..., 8}` contains one. -/
theorem vdw_3_3_exact_eq_9 :
    (∃ col : Nat → Bool, ¬ HasMonoAP 8 3 col true ∧ ¬ HasMonoAP 8 3 col false) ∧
    (∀ col : Nat → Bool, HasMonoAP 9 3 col true ∨ HasMonoAP 9 3 col false) :=
  ⟨⟨vdw33Witness8, mrst_vdw_3_3_witness8_no_mono_ap⟩, vdw_3_3_upper_bound_9⟩


/-! ============================================================================
    PART 2: EXACT CAMERON–ERDŐS SUM-FREE SUBSET FAMILIES (`M26`)
    ============================================================================ -/


/-- A subset `A ⊆ ℕ` is sum-free if `x + y = z` has no solutions with `x, y, z ∈ A`. -/
def IsSumFree (A : Nat → Bool) : Prop :=
  ∀ x y z, A x = true → A y = true → A z = true → x + y ≠ z


/-- **ORIGINAL M26 THEOREM 3 (CAMERON–ERDŐS ODD-SUBLATTICE SUM-FREE FAMILY, VERBATIM):**
    Every subset `A` supported on odd integers is unconditionally sum-free. -/
theorem cameron_erdos_odd_sumfree_family (A : Nat → Bool) (hodd : ∀ x, A x = true → x % 2 = 1) :
    IsSumFree A := by
  intro x y z hx hy hz hsum
  have ex := hodd x hx
  have ey := hodd y hy
  have ez := hodd z hz
  omega


/-- **ORIGINAL M26 THEOREM 4 (CAMERON–ERDŐS UPPER-HALF SUM-FREE FAMILY, VERBATIM):**
    Every subset `A` supported on `{m + 1, ..., 2 * m}` is unconditionally sum-free. -/
theorem cameron_erdos_upper_half_sumfree_family (m : Nat) (A : Nat → Bool)
    (hupp : ∀ x, A x = true → m < x ∧ x <= 2 * m) :
    IsSumFree A := by
  intro x y z hx hy hz hsum
  have ⟨hx1, _⟩ := hupp x hx
  have ⟨hy1, _⟩ := hupp y hy
  have ⟨_, hz2⟩ := hupp z hz
  omega


/-- Odd-endpoint sharpening: every subset supported on `{m + 1, ..., 2 * m + 1}` is also
    unconditionally sum-free (giving `2^(m + 1)` sum-free subsets of `{1, ..., 2 * m + 1}`). -/
theorem cameron_erdos_upper_half_odd_endpoint (m : Nat) (A : Nat → Bool)
    (hupp : ∀ x, A x = true → m < x ∧ x <= 2 * m + 1) :
    IsSumFree A := by
  intro x y z hx hy hz hsum
  have ⟨hx1, _⟩ := hupp x hx
  have ⟨hy1, _⟩ := hupp y hy
  have ⟨_, hz2⟩ := hupp z hz
  omega


/-- Count of elements `x < n` satisfying a boolean predicate `P`. -/
def countBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow P n + (if P n = true then 1 else 0)


/-- Exact support cardinality of odd integers in `{1, ..., N}`:
    there are `(N + 1) / 2` odd integers in `{1, ..., N}`, yielding `2^((N + 1) / 2)`
    distinct odd-supported sum-free subsets. -/
theorem count_odd_in_one_to_N :
    ∀ N : Nat, countBelow (fun x => decide (1 <= x ∧ x % 2 = 1)) (N + 1) = (N + 1) / 2
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := count_odd_in_one_to_N n
    change (countBelow (fun x => decide (1 <= x ∧ x % 2 = 1)) (n + 1) +
            (if decide (1 <= n + 1 ∧ (n + 1) % 2 = 1) = true then 1 else 0)) +
            (if decide (1 <= n + 2 ∧ (n + 2) % 2 = 1) = true then 1 else 0) = (n + 2 + 1) / 2
    rw [ih]
    by_cases hpar : n % 2 = 0
    · have h1 : decide (1 <= n + 1 ∧ (n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      have h2 : decide (1 <= n + 2 ∧ (n + 2) % 2 = 1) = false := decide_eq_false (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      omega
    · have h1 : decide (1 <= n + 1 ∧ (n + 1) % 2 = 1) = false := decide_eq_false (by omega)
      have h2 : decide (1 <= n + 2 ∧ (n + 2) % 2 = 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      omega


/-- Exact support cardinality of the upper half `{m + 1, ..., 2 * m}` inside `{1, ..., 2 * m}`:
    there are exactly `m` elements, yielding `2^m` distinct upper-half sum-free subsets. -/
theorem count_upper_half_in_one_to_2m (m : Nat) :
    countBelow (fun x => decide (m < x ∧ x <= 2 * m)) (2 * m + 1) = m := by
  have hgen : ∀ k : Nat, k <= 2 * m + 1 →
      countBelow (fun x => decide (m < x ∧ x <= 2 * m)) k = k - (m + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [countBelow]
    | succ q ih =>
      intro hq
      simp only [countBelow]
      rw [ih (by omega)]
      by_cases hgt : m < q
      · have htrue : decide (m < q ∧ q <= 2 * m) = true := decide_eq_true (by omega)
        simp [htrue]
        omega
      · have hfalse : decide (m < q ∧ q <= 2 * m) = false := decide_eq_false (by omega)
        simp [hfalse]
        omega
  have hfull := hgen (2 * m + 1) (Nat.le_refl _)
  omega


/-- Non-vacuity witnesses for both Cameron–Erdős sum-free families: the full odd set
    and (for every `m >= 1`) the full upper half `{m + 1, ..., 2 * m}` are nonempty
    and sum-free. -/
theorem nonvacuity_cameron_erdos_families (m : Nat) (hm : 1 <= m) :
    (∃ A : Nat → Bool, (∃ x, A x = true) ∧ (∀ x, A x = true → x % 2 = 1) ∧ IsSumFree A) ∧
    (∃ A : Nat → Bool, (∃ x, A x = true) ∧ (∀ x, A x = true → m < x ∧ x <= 2 * m) ∧ IsSumFree A) := by
  constructor
  · let Aodd : Nat → Bool := fun x => decide (x % 2 = 1)
    have hodd : ∀ x, Aodd x = true → x % 2 = 1 := fun x hx => of_decide_eq_true hx
    exact ⟨Aodd, ⟨1, by decide⟩, hodd, cameron_erdos_odd_sumfree_family Aodd hodd⟩
  · let Aupp : Nat → Bool := fun x => decide (m < x ∧ x <= 2 * m)
    have hupp : ∀ x, Aupp x = true → m < x ∧ x <= 2 * m := fun x hx => of_decide_eq_true hx
    have hne : Aupp (2 * m) = true := decide_eq_true (by omega)
    exact ⟨Aupp, ⟨2 * m, hne⟩, hupp, cameron_erdos_upper_half_sumfree_family m Aupp hupp⟩


/-! ============================================================================
    PART 3: EXACT ALGEBRAIC BOUNDED-COEFFICIENT POLYNOMIAL ROOT-FREE CERTIFICATES
    ============================================================================ -/


/-- Finite integer sum `∑_{i = 0}^{k - 1} f(i)`. -/
def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k


theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega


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


private theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]


private theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind


private theorem intFinSum_neg (f : Nat → Int) :
    ∀ k, intFinSum (fun i => -f i) k = -intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_neg f k]
    omega


private theorem intFinSum_succ_shift (f : Nat → Int) :
    ∀ n, intFinSum f (n + 1) = f 0 + intFinSum (fun i => f (i + 1)) n
  | 0 => by simp [intFinSum]
  | q + 1 => by
    have ih := intFinSum_succ_shift f q
    change intFinSum f (q + 1) + f (q + 1) = f 0 + (intFinSum (fun i => f (i + 1)) q + f (q + 1))
    rw [ih]
    omega


private theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]


/-- Scaled alternating evaluation `r^D * P(-1 / r) = ∑_{k = 0}^{D} (-1)^k * c_k * r^(D - k)`. -/
def scaledPolyNeg (D : Nat) (c : Nat → Int) (r : Int) : Int :=
  intFinSum (fun k => (if k % 2 = 0 then (1 : Int) else -1) * c k * r ^ (D - k)) (D + 1)


theorem int_pow_pos {r : Int} (hr : 0 < r) : ∀ k, 0 < r ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hr k) hr


private theorem int_pow_nonneg {a : Int} (ha : 0 <= a) : ∀ k, 0 <= a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg ha k) ha


theorem int_pow_le_pow {a b : Int} (ha : 0 <= a) (hab : a <= b) : ∀ k, a ^ k <= b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 <= b := by omega
    have hnn : 0 <= b ^ k := int_pow_nonneg hb k
    exact Int.mul_le_mul (int_pow_le_pow ha hab k) hab ha hnn


private theorem int_mul_pow (a b : Int) : ∀ k, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, int_mul_pow a b k]
    grind


/-- Exact geometric telescoping identity:
    `(r - M) * ∑_{i = 0}^{n - 1} M^(i + 1) * r^(n - (i + 1)) = M * r^n - M^(n + 1)`. -/
theorem geom_telescoping_identity (M r : Int) :
    ∀ n : Nat,
      (r - M) * intFinSum (fun i => M ^ (i + 1) * r ^ (n - (i + 1))) n =
      M * r ^ n - M ^ (n + 1)
  | 0 => by
    simp [intFinSum, Int.pow_one]
  | q + 1 => by
    have ih := geom_telescoping_identity M r q
    have hrec :
        intFinSum (fun i => M ^ (i + 1) * r ^ (q + 1 - (i + 1))) (q + 1) =
        r * intFinSum (fun i => M ^ (i + 1) * r ^ (q - (i + 1))) q + M ^ (q + 1) := by
      simp only [intFinSum, Nat.sub_self, Int.pow_zero, Int.mul_one]
      congr 1
      rw [← intFinSum_mul_left r (fun i => M ^ (i + 1) * r ^ (q - (i + 1))) q]
      apply intFinSum_congr q
      intro i hi
      have he : q + 1 - (i + 1) = (q - (i + 1)) + 1 := by omega
      rw [he, Int.pow_succ]
      grind
    rw [hrec, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (r - M) r, Int.mul_assoc, ih]
    rw [Int.pow_succ r q, Int.pow_succ M (q + 1)]
    grind


/-- **SHARP BOUNDARY STRENGTHENING (`2 * M <= r`):**
    Even at the closed boundary `r = 2 * M` (i.e. `z = -1 / (2 * M)`), every polynomial
    `P(z) = 1 + ∑_{k = 1}^{D} c_k z^k` with `0 <= c_k <= M^k` (`M >= 1`) satisfies
    `M^D <= r^D * P(-1 / r)` (and hence `0 < r^D * P(-1 / r)`). -/
theorem leeyang_indep_poly_boundary_bound (D : Nat) (c : Nat → Int) (M r : Int)
    (hM : 1 <= M) (hr : 2 * M <= r)
    (hc0 : c 0 = 1) (hcb : ∀ k, 1 <= k → k <= D → 0 <= c k ∧ c k <= M ^ k) :
    M ^ D <= scaledPolyNeg D c r := by
  have hr_pos : 0 < r := by omega
  have hsplit :
      scaledPolyNeg D c r =
      r ^ D + intFinSum
        (fun i => (if (i + 1) % 2 = 0 then (1 : Int) else -1) * c (i + 1) * r ^ (D - (i + 1))) D := by
    unfold scaledPolyNeg
    rw [intFinSum_succ_shift _ D]
    simp [hc0]
  rw [hsplit]
  have hlb_pt : ∀ i, i < D →
      -(M ^ (i + 1) * r ^ (D - (i + 1))) <=
      (if (i + 1) % 2 = 0 then (1 : Int) else -1) * c (i + 1) * r ^ (D - (i + 1)) := by
    intro i hi
    have ⟨hc_nn, hc_le⟩ := hcb (i + 1) (by omega) (by omega)
    have hrp : 0 <= r ^ (D - (i + 1)) := Int.le_of_lt (int_pow_pos hr_pos _)
    split
    · have h1 : 0 <= c (i + 1) * r ^ (D - (i + 1)) := Int.mul_nonneg hc_nn hrp
      have h2 : 0 <= M ^ (i + 1) * r ^ (D - (i + 1)) := Int.mul_nonneg (Int.le_trans hc_nn hc_le) hrp
      grind
    · have h1 := Int.mul_le_mul_of_nonneg_right hc_le hrp
      grind
  have hlb := intFinSum_mono D hlb_pt
  rw [intFinSum_neg] at hlb
  have hTD := geom_telescoping_identity M r D
  have hrm_pos : 0 < r - M := by omega
  have hpow_le : M ^ D <= r ^ D := int_pow_le_pow (by omega) (by omega) D
  have hgap_nn : 0 <= (r - 2 * M) * (r ^ D - M ^ D) := Int.mul_nonneg (by omega) (by omega)
  have hident :
      (r - M) * (r ^ D - M ^ D) - (M * r ^ D - M ^ (D + 1)) =
      (r - 2 * M) * (r ^ D - M ^ D) := by
    rw [Int.pow_succ M D]
    grind
  have hprod_le :
      (r - M) * intFinSum (fun i => M ^ (i + 1) * r ^ (D - (i + 1))) D <=
      (r - M) * (r ^ D - M ^ D) := by
    omega
  have hsum_le : intFinSum (fun i => M ^ (i + 1) * r ^ (D - (i + 1))) D <= r ^ D - M ^ D := by
    by_cases hle : intFinSum (fun i => M ^ (i + 1) * r ^ (D - (i + 1))) D <= r ^ D - M ^ D
    · exact hle
    · exfalso
      have hgt :
          (r - M) * (r ^ D - M ^ D) <
          (r - M) * intFinSum (fun i => M ^ (i + 1) * r ^ (D - (i + 1))) D :=
        Int.mul_lt_mul_of_pos_left (by omega) hrm_pos
      omega
  omega


/-- **ORIGINAL M26 THEOREM 5 (EXACT ALGEBRAIC ZERO-FREE CERTIFICATE AT `z = -1 / r`, VERBATIM):**
    For any polynomial `P(z) = 1 + ∑_{k = 1}^{D} c_k z^k` with `0 <= c_k <= M^k` (`M >= 1`):
    at every negative unit fraction `-1 / r` with `2 * M < r`, the scaled evaluation
    `r^D * P(-1 / r)` is strictly positive. -/
theorem leeyang_indep_poly_root_free_disk (D : Nat) (c : Nat → Int) (M r : Int)
    (hM : 1 <= M) (hr : 2 * M < r)
    (hc0 : c 0 = 1) (hcb : ∀ k, 1 <= k → k <= D → 0 <= c k ∧ c k <= M ^ k) :
    0 < scaledPolyNeg D c r := by
  have hbd := leeyang_indep_poly_boundary_bound D c M r hM (by omega) hc0 hcb
  have hMp : 0 < M ^ D := int_pow_pos (by omega) D
  omega


/-- Cleared-denominator evaluation `q^D * P(-p / q)` at an arbitrary negative rational
    `-p / q` (`p >= 0`, `q > 0`). -/
def scaledPolyNegRat (D : Nat) (c : Nat → Int) (p q : Int) : Int :=
  intFinSum (fun k => (if k % 2 = 0 then (1 : Int) else -1) * c k * p ^ k * q ^ (D - k)) (D + 1)


/-- **GENERAL RATIONAL STRENGTHENING (`-p / q ∈ [-1 / (2 * M), 0]`):**
    Extends `leeyang_indep_poly_root_free_disk` from unit fractions `-1 / r` to all
    negative rationals `-p / q` satisfying `0 <= p`, `0 < q`, and `2 * M * p <= q`. -/
theorem leeyang_indep_poly_root_free_neg_rat (D : Nat) (c : Nat → Int) (M p q : Int)
    (hM : 1 <= M) (hp : 0 <= p) (hq : 0 < q) (hrat : 2 * M * p <= q)
    (hc0 : c 0 = 1) (hcb : ∀ k, 1 <= k → k <= D → 0 <= c k ∧ c k <= M ^ k) :
    0 < scaledPolyNegRat D c p q := by
  by_cases hp0 : p = 0
  · subst hp0
    unfold scaledPolyNegRat
    rw [intFinSum_succ_shift _ D]
    have hzero :
        intFinSum
          (fun i => (if (i + 1) % 2 = 0 then (1 : Int) else -1) * c (i + 1) * (0 : Int) ^ (i + 1) * q ^ (D - (i + 1))) D = 0 := by
      calc intFinSum
            (fun i => (if (i + 1) % 2 = 0 then (1 : Int) else -1) * c (i + 1) * (0 : Int) ^ (i + 1) * q ^ (D - (i + 1))) D
          = intFinSum (fun _ => (0 : Int)) D :=
            intFinSum_congr D (fun i _ => by rw [Int.pow_succ]; grind)
        _ = 0 := intFinSum_zero D
    rw [hzero]
    have hqD : 0 < q ^ D := int_pow_pos hq D
    simp [hc0]
    exact hqD
  · have hp1 : 1 <= p := by omega
    have hMp : 1 <= M * p := by
      have h := Int.mul_le_mul hM hp1 (by omega) (by omega)
      omega
    have h2Mp : 2 * (M * p) <= q := by grind
    let c' : Nat → Int := fun k => c k * p ^ k
    have hc'0 : c' 0 = 1 := by
      simp [c', hc0]
    have hc'b : ∀ k, 1 <= k → k <= D → 0 <= c' k ∧ c' k <= (M * p) ^ k := by
      intro k hk1 hkD
      have ⟨hc_nn, hc_le⟩ := hcb k hk1 hkD
      have hp_nn : 0 <= p ^ k := int_pow_nonneg hp k
      refine ⟨Int.mul_nonneg hc_nn hp_nn, ?_⟩
      rw [int_mul_pow M p k]
      exact Int.mul_le_mul_of_nonneg_right hc_le hp_nn
    have hbd := leeyang_indep_poly_boundary_bound D c' (M * p) q hMp h2Mp hc'0 hc'b
    have heq : scaledPolyNegRat D c p q = scaledPolyNeg D c' q := by
      unfold scaledPolyNegRat scaledPolyNeg
      apply intFinSum_congr (D + 1)
      intro k _
      dsimp [c']
      grind
    rw [heq]
    have hpos : 0 < (M * p) ^ D := int_pow_pos (by omega) D
    omega


/-- Non-vacuity witness for `leeyang_indep_poly_root_free_disk`:
    for `P(z) = 1 + 2 z + 4 z^2` (`D = 2`, `M = 2`, `r = 5`), all premises hold and
    `5^2 * P(-1/5) = 25 - 10 + 4 = 19 > 0`. -/
theorem nonvacuity_leeyang_indep_poly_root_free_disk :
    ∃ (D : Nat) (c : Nat → Int) (M r : Int),
      1 <= M ∧ 2 * M < r ∧ c 0 = 1 ∧
      (∀ k, 1 <= k → k <= D → 0 <= c k ∧ c k <= M ^ k) ∧
      scaledPolyNeg D c r = 19 ∧ 0 < scaledPolyNeg D c r := by
  let c : Nat → Int := fun k => if k = 0 then 1 else if k = 1 then 2 else 4
  have hc0 : c 0 = 1 := rfl
  have hcb : ∀ k, 1 <= k → k <= 2 → 0 <= c k ∧ c k <= (2 : Int) ^ k := by
    intro k hk1 hk2
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · decide
    · decide
  have hval : scaledPolyNeg 2 c 5 = 19 := by decide
  have hpos := leeyang_indep_poly_root_free_disk 2 c 2 5 (by omega) (by omega) hc0 hcb
  exact ⟨2, c, 2, 5, by omega, by omega, hc0, hcb, hval, hpos⟩


end Erdos142.M20M26MixedVdWLeeYang
