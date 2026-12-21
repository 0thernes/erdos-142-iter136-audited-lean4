set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M093 — Dyadic Reciprocal-Sum Bridge and Integer-Floor Inverse-Square Telescoping

- **Original atlas filename:** `S5_Erdos142_Supersat_Behrend_Duality.lean`
- **Namespace:** `Erdos142.S5Erdos142Erdos3Duality`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (and the Erdős–Turán conjecture / Erdős Problem #3) remain **OPEN**
worldwide; nothing in this module proves a new upper bound on `r_k(N)`, establishes
`r_k(N) = O(N / (log N)^2)`, or resolves either open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to three tactic/syntax issues: (1) a single-line
`have he : ... := by omega; rw [he]; ...` in `natFinSum_split` where `; rw [he]` was
parsed inside `by omega`; (2) `simp only [natFinSum]` inside `s5_telescoping_inv_sq_bound`
over-unfolding `natFinSum ... (r + 2)` two levels instead of one, desynchronizing it from
the induction hypothesis; and (3) `omega` not synthesizing `0 <= D / (q + 1)` for a
non-constant divisor in the final step of `s5_telescoping_inv_sq_bound`. No mathematical
defects were found in any of the 10 original theorem statements or their proof strategies.
All 10 original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by 4 supplementary witness/nonvacuity theorems exhibiting
the infinite 3-AP-free set of powers of two (`pow2Set`) as a concrete non-empty instance
satisfying both conditional dyadic block-bound hypotheses for all scales `M`.

**Exact formal boundary:** Despite the legacy atlas filename referencing supersaturation
and Behrend duality, this module formalizes only the elementary integer-floor dyadic
summation bridge: (1) finite-sum helpers and `nat_div_antitone`; (2) exact dyadic
decomposition `natFinSum_dyadic_decomp` on `[0, 2^M)` for `f 0 = 0`; (3) the scaled
reciprocal-sum dyadic upper bound `s5_erdos142_to_erdos3_dyadic_reciprocal_bridge` for
any Boolean indicator `A : Nat → Bool` with dyadic block upper bounds `R m`; (4) the
unconditional integer-floor telescoping inequality `s5_telescoping_inv_sq_bound`
(`∑_{m < M} ⌊D / (m + 1)^2⌋ <= 2 * D` for all `D, M`); and (5) the conditional
implication `s5_erdos142_quadratic_log_implies_erdos3_convergent` showing that if
`|A ∩ [2^m, 2^{m+1})| * (m + 1)^2 <= C * 2^m` for all `m < M`, then
`∑_{1 <= n < 2^M, n ∈ A} ⌊D / n⌋ <= 2 * (C * D)` for every scaling denominator `D`
(in particular, choosing `D` to be a common multiple of `1, ..., 2^M - 1` eliminates
floor rounding on the left-hand side and recovers the rational bound `<= 2 * C`).
Neither `k`-AP-freeness of `A` nor `r_k(N)` is built into the bridge hypotheses, and
neither supersaturation nor Behrend's construction is formalized here.
-/

namespace Erdos142.S5Erdos142Erdos3Duality

def natFinSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natFinSum f k + f k

theorem natFinSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = g i) → natFinSum f k = natFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natFinSum]
    rw [natFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natFinSum_add (f g : Nat → Nat) :
    ∀ k, natFinSum (fun i => f i + g i) k = natFinSum f k + natFinSum g k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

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

theorem natFinSum_split (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f a b]
    omega

theorem nat_div_antitone (D a b : Nat) (ha : 0 < a) (hab : a <= b) : D / b <= D / a := by
  have h1 : (D / b) * a <= (D / b) * b := Nat.mul_le_mul_left (D / b) hab
  have h2 : (D / b) * b <= D := Nat.div_mul_le_self D b
  exact (Nat.le_div_iff_mul_le ha).mpr (Nat.le_trans h1 h2)

/-- Exact dyadic decomposition of `∑_{n = 0}^{2^M - 1} f n` when `f 0 = 0`:
    `natFinSum f (2^M) = ∑_{m = 0}^{M - 1} ∑_{i = 0}^{2^m - 1} f (2^m + i)`. -/
theorem natFinSum_dyadic_decomp (f : Nat → Nat) (hf0 : f 0 = 0) :
    ∀ M, natFinSum f (2 ^ M) = natFinSum (fun m => natFinSum (fun i => f (2 ^ m + i)) (2 ^ m)) M
  | 0 => by simp [natFinSum, hf0]
  | M + 1 => by
    have h2 : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by
      rw [Nat.pow_succ]
      omega
    rw [h2, natFinSum_split f (2 ^ M) (2 ^ M), natFinSum_dyadic_decomp f hf0 M]
    simp [natFinSum]

/-- **MAIN S5 THEOREM 1 (EXACT DYADIC RECIPROCAL-SUM BRIDGE):**
    For any subset indicator `A : Nat → Bool`, scaling denominator `D : Nat`,
    dyadic horizon `M : Nat`, and dyadic block upper bounds `R : Nat → Nat` satisfying
    `|A ∩ [2^m, 2^{m+1})| <= R m` for all `m < M`:
      `∑_{n < 2^M, n >= 1} (if A n then D / n else 0) <= ∑_{m < M} R m * (D / 2^m)`. -/
theorem s5_erdos142_to_erdos3_dyadic_reciprocal_bridge (A : Nat → Bool) (D M : Nat) (R : Nat → Nat)
    (hblock : ∀ m, m < M → natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) <= R m) :
    natFinSum (fun n => if n = 0 then 0 else if A n then D / n else 0) (2 ^ M) <=
    natFinSum (fun m => R m * (D / 2 ^ m)) M := by
  rw [natFinSum_dyadic_decomp _ rfl M]
  apply natFinSum_mono M
  intro m hm
  have h2m : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hpt : ∀ i, i < 2 ^ m →
      (if 2 ^ m + i = 0 then 0 else if A (2 ^ m + i) then D / (2 ^ m + i) else 0) <=
      (if A (2 ^ m + i) then 1 else 0) * (D / 2 ^ m) := by
    intro i _
    have hnz : 2 ^ m + i ≠ 0 := by omega
    simp only [hnz, ite_false]
    cases A (2 ^ m + i)
    · simp
    · simp only [ite_true, Nat.one_mul]
      exact nat_div_antitone D (2 ^ m) (2 ^ m + i) h2m (by omega)
  have h1 := natFinSum_mono (2 ^ m) hpt
  have hmul_r : ∀ (g : Nat → Nat) k c, natFinSum (fun i => g i * c) k = natFinSum g k * c := by
    intro g k c
    induction k with
    | zero => simp [natFinSum]
    | succ q ih =>
      simp only [natFinSum]
      rw [ih, Nat.add_mul]
  rw [hmul_r] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (D / 2 ^ m) (hblock m hm))

/-- **MAIN S5 THEOREM 2 (EXACT INTEGER-FLOOR TELESCOPING BOUND):**
    For all `D, M : Nat`, `∑_{m < M} ⌊D / (m + 1)^2⌋ <= 2 * D`, proved directly in
    exact natural arithmetic via the integer-floor telescoping step
    `⌊D / (m + 1)^2⌋ + ⌊D / (m + 1)⌋ <= ⌊D / m⌋` for all `m >= 1`. -/
theorem s5_telescoping_inv_sq_bound (D : Nat) :
    ∀ M, natFinSum (fun m => D / ((m + 1) * (m + 1))) M <= 2 * D := by
  have hstep : ∀ m, 1 <= m → D / ((m + 1) * (m + 1)) + D / (m + 1) <= D / m := by
    intro m hm
    have hle1 : D / ((m + 1) * (m + 1)) <= D / (m * (m + 1)) :=
      nat_div_antitone D (m * (m + 1)) ((m + 1) * (m + 1))
        (Nat.mul_pos (by omega) (by omega))
        (Nat.mul_le_mul_right (m + 1) (by omega))
    have ha : (D / (m * (m + 1))) * (m * (m + 1)) <= D := Nat.div_mul_le_self D (m * (m + 1))
    have hb : (D / (m + 1)) * (m + 1) <= D := Nat.div_mul_le_self D (m + 1)
    have hmul : ((D / (m * (m + 1)) + D / (m + 1)) * m) * (m + 1) <= D * (m + 1) := by
      have hbm : m * ((D / (m + 1)) * (m + 1)) <= m * D := Nat.mul_le_mul_left m hb
      have hL : ((D / (m * (m + 1)) + D / (m + 1)) * m) * (m + 1) =
                (D / (m * (m + 1))) * (m * (m + 1)) + m * ((D / (m + 1)) * (m + 1)) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
            Nat.mul_left_comm (D / (m + 1)) m (m + 1)]
      have hR : D + m * D = D * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D m, Nat.add_comm]
      omega
    have hcan := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < m + 1)
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hcan
    omega
  have hind : ∀ M, 1 <= M → natFinSum (fun m => D / ((m + 1) * (m + 1))) M + D / M <= 2 * D := by
    intro M
    induction M with
    | zero =>
      intro h
      omega
    | succ q ih =>
      intro _
      cases q with
      | zero =>
        simp [natFinSum]
        omega
      | succ r =>
        have ih' := ih (by omega)
        have hst := hstep (r + 1) (by omega)
        change natFinSum (fun m => D / ((m + 1) * (m + 1))) (r + 1) +
            D / ((r + 1 + 1) * (r + 1 + 1)) + D / (r + 1 + 1) <= 2 * D
        omega
  intro M
  cases M with
  | zero => simp [natFinSum]
  | succ q =>
    exact Nat.le_trans (Nat.le_add_right _ (D / (q + 1))) (hind (q + 1) (Nat.succ_pos q))

/-- **MAIN S5 COROLLARY (`s5_erdos142_quadratic_log_implies_erdos3_convergent`):**
    Conditional exact integer-floor implication: for any `A : Nat → Bool`, scaling
    denominator `D`, dyadic horizon `M`, and constant `C`, if every dyadic block `m < M`
    satisfies `|A ∩ [2^m, 2^{m+1})| * (m + 1)^2 <= C * 2^m`, then the scaled partial
    reciprocal sum on `[1, 2^M)` satisfies `∑_{1 <= n < 2^M, n ∈ A} ⌊D / n⌋ <= 2 * (C * D)`. -/
theorem s5_erdos142_quadratic_log_implies_erdos3_convergent (A : Nat → Bool) (D M C : Nat)
    (hblock : ∀ m, m < M → natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) * ((m + 1) * (m + 1)) <= C * 2 ^ m) :
    natFinSum (fun n => if n = 0 then 0 else if A n then D / n else 0) (2 ^ M) <= 2 * (C * D) := by
  have hstep1 := s5_erdos142_to_erdos3_dyadic_reciprocal_bridge A D M
    (fun m => natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m))
    (fun _ _ => Nat.le_refl _)
  have hstep2 : natFinSum (fun m => natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) * (D / 2 ^ m)) M <=
                natFinSum (fun m => (C * D) / ((m + 1) * (m + 1))) M := by
    apply natFinSum_mono M
    intro m hm
    have hbm := hblock m hm
    have hdm : (D / 2 ^ m) * 2 ^ m <= D := Nat.div_mul_le_self D (2 ^ m)
    have hmul : (natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) * (D / 2 ^ m)) * ((m + 1) * (m + 1)) <= C * D := by
      have h1 := Nat.mul_le_mul_right (D / 2 ^ m) hbm
      have h2 := Nat.mul_le_mul_left C hdm
      have hL : (natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) * (D / 2 ^ m)) * ((m + 1) * (m + 1)) =
                natFinSum (fun i => if A (2 ^ m + i) then 1 else 0) (2 ^ m) * ((m + 1) * (m + 1)) * (D / 2 ^ m) := by
        rw [Nat.mul_right_comm]
      have hM : C * 2 ^ m * (D / 2 ^ m) = C * ((D / 2 ^ m) * 2 ^ m) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) (D / 2 ^ m)]
      rw [hL]
      rw [hM] at h1
      exact Nat.le_trans h1 h2
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr hmul
  exact Nat.le_trans (Nat.le_trans hstep1 hstep2) (s5_telescoping_inv_sq_bound (C * D) M)

/-! ### Non-Vacuity Witnesses (Infinite 3-AP-Free Set of Powers of Two) -/

/-- Decidable indicator for the infinite set `{2^m : m ∈ Nat}` of powers of two. -/
def pow2Set (n : Nat) : Bool :=
  decide (∃ m, m < n ∧ 2 ^ m = n)

private theorem lt_two_pow : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := lt_two_pow m
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    omega

private theorem pow2Set_eq_true_iff (n : Nat) : pow2Set n = true ↔ ∃ m, 2 ^ m = n := by
  unfold pow2Set
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, lt_two_pow m, rfl⟩

private theorem pow2Set_between_false (m i : Nat) (hi0 : 0 < i) (hi : i < 2 ^ m) :
    pow2Set (2 ^ m + i) = false := by
  cases h : pow2Set (2 ^ m + i) with
  | false => rfl
  | true =>
    exfalso
    rcases (pow2Set_eq_true_iff (2 ^ m + i)).mp h with ⟨k, hk⟩
    by_cases hkm : k <= m
    · have hle : 2 ^ k <= 2 ^ m := Nat.pow_le_pow_right (by omega) hkm
      omega
    · have hmk : m + 1 <= k := by omega
      have hle : 2 ^ (m + 1) <= 2 ^ k := Nat.pow_le_pow_right (by omega) hmk
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]
        omega
      omega

/-- Every dyadic block `[2^m, 2^{m+1})` contains exactly one element of `pow2Set`
    (namely `2^m`). -/
theorem pow2Set_dyadic_block_card (m : Nat) :
    natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) (2 ^ m) = 1 := by
  have h2m : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hsplit : 1 + (2 ^ m - 1) = 2 ^ m := by omega
  have hsp := natFinSum_split (fun i => if pow2Set (2 ^ m + i) then 1 else 0) 1 (2 ^ m - 1)
  rw [hsplit] at hsp
  rw [hsp]
  have hhead : natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) 1 = 1 := by
    have ht : pow2Set (2 ^ m) = true := (pow2Set_eq_true_iff _).mpr ⟨m, rfl⟩
    simp [natFinSum, ht]
  have htail : natFinSum (fun i => if pow2Set (2 ^ m + (1 + i)) then 1 else 0) (2 ^ m - 1) = 0 := by
    rw [natFinSum_congr (g := fun _ => 0) (2 ^ m - 1) (fun i hi => by
      have hf := pow2Set_between_false m (1 + i) (by omega) (by omega)
      simp [hf])]
    rw [natFinSum_const]
    omega
  rw [hhead, htail]

/-- The set `pow2Set = {2^m : m ∈ Nat}` contains no non-trivial 3-term arithmetic progression. -/
theorem pow2Set_three_ap_free (a d : Nat) (hd : 0 < d) :
    ¬(pow2Set a = true ∧ pow2Set (a + d) = true ∧ pow2Set (a + 2 * d) = true) := by
  rintro ⟨ha, hb, hc⟩
  rcases (pow2Set_eq_true_iff a).mp ha with ⟨x, hx⟩
  rcases (pow2Set_eq_true_iff (a + d)).mp hb with ⟨y, hy⟩
  rcases (pow2Set_eq_true_iff (a + 2 * d)).mp hc with ⟨z, hz⟩
  have hyz : y < z := by
    by_cases hzy : z <= y
    · have hle : 2 ^ z <= 2 ^ y := Nat.pow_le_pow_right (by omega) hzy
      omega
    · omega
  have hle : 2 ^ (y + 1) <= 2 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ (y + 1) = 2 * 2 ^ y := by
    rw [Nat.pow_succ]
    omega
  have hxpos : 0 < 2 ^ x := Nat.pow_pos (by omega)
  omega

private theorem sq_succ_le_three_mul_two_pow : ∀ m : Nat, (m + 1) * (m + 1) <= 3 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | m + 3 => by
    have ih : (m + 3) * (m + 3) <= 3 * 2 ^ (m + 2) := sq_succ_le_three_mul_two_pow (m + 2)
    have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
      rw [Nat.pow_succ]
      omega
    have hstep : (m + 4) * (m + 4) <= 2 * ((m + 3) * (m + 3)) := by
      have hsq : 2 <= (m + 2) * (m + 2) := by
        have h1 : 2 <= m + 2 := by omega
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right (m + 2) (by omega))
      have hdiff : (m + 4) * (m + 4) + (m + 2) * (m + 2) = 2 * ((m + 3) * (m + 3)) + 2 := by
        have hA : (m + 4) * (m + 4) = m * m + 8 * m + 16 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have hB : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have hC : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        omega
      omega
    change (m + 4) * (m + 4) <= 3 * 2 ^ (m + 3)
    rw [hpow]
    omega

/-- Non-vacuity witness for `s5_erdos142_to_erdos3_dyadic_reciprocal_bridge`:
    `pow2Set` is an infinite 3-AP-free set satisfying the dyadic block bound `R m = 1`
    at every scale `M`, yielding an explicit scaled reciprocal-sum upper bound. -/
theorem nonvacuity_s5_erdos142_to_erdos3_dyadic_reciprocal_bridge (D M : Nat) :
    (∀ m, m < M → natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) (2 ^ m) <= 1) ∧
    natFinSum (fun n => if n = 0 then 0 else if pow2Set n then D / n else 0) (2 ^ M) <=
      natFinSum (fun m => 1 * (D / 2 ^ m)) M := by
  have hblock : ∀ m, m < M → natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) (2 ^ m) <= 1 := by
    intro m _
    rw [pow2Set_dyadic_block_card m]
    exact Nat.le_refl 1
  exact ⟨hblock, s5_erdos142_to_erdos3_dyadic_reciprocal_bridge pow2Set D M (fun _ => 1) hblock⟩

/-- Non-vacuity witness for `s5_erdos142_quadratic_log_implies_erdos3_convergent`:
    `pow2Set` is an infinite 3-AP-free set satisfying the quadratic-log dyadic block
    density bound with `C = 3` at every scale `M`, yielding the uniform scaled
    reciprocal-sum upper bound `<= 2 * (3 * D)`. -/
theorem nonvacuity_s5_erdos142_quadratic_log_implies_erdos3_convergent (D M : Nat) :
    (∀ m, m < M →
      natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) (2 ^ m) * ((m + 1) * (m + 1)) <= 3 * 2 ^ m) ∧
    natFinSum (fun n => if n = 0 then 0 else if pow2Set n then D / n else 0) (2 ^ M) <= 2 * (3 * D) := by
  have hblock : ∀ m, m < M →
      natFinSum (fun i => if pow2Set (2 ^ m + i) then 1 else 0) (2 ^ m) * ((m + 1) * (m + 1)) <= 3 * 2 ^ m := by
    intro m _
    rw [pow2Set_dyadic_block_card m, Nat.one_mul]
    exact sq_succ_le_three_mul_two_pow m
  exact ⟨hblock, s5_erdos142_quadratic_log_implies_erdos3_convergent pow2Set D M 3 hblock⟩

end Erdos142.S5Erdos142Erdos3Duality
