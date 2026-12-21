set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  # Module M009 — Constructive Ruzsa Covering Lemma on `Z / N Z`

  * **Original draft filename:** `RuzsaCoveringCore.lean`
  * **Namespace:** `Erdos142.RuzsaCovering`
  * **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, Independent Researcher)
  * **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (Epistemic class: `E_FormalizedKnown`)
  * **Raw compilation baseline:** Failed under Lean 4.36.0 solely due to proof-script tactic errors
    (over-simplified `simp` goal in `countBelow_mono`, `cases` generalization on boolean `ite` in
    `countBelow_disj_or`, `Nat.add_mod`/`Nat.mod_mod` rewrite pattern mismatches in modular arithmetic
    lemmas, rewrite ordering in `countBelow_shift_split`, `induction N` generalizing local hypotheses
    in `greedyPack_inv`, and unreduced local `let`-bindings in `by_cases` conditions).

  ## Honest Scope & Mathematical Audit
  * **Erdős Problem #142 remains open worldwide.** This module does not establish bounds on `r_k(N)`
    or resolve Erdős #142.
  * **Defects found:** None. Every original theorem statement is mathematically true and is proved
    verbatim here without weakening.
  * **What IS proved:** A standalone, zero-Mathlib, constructive (choice-free) formalization of
    Ruzsa's covering lemma on `Z / N Z` for all `N > 0` and all subsets `A, B : Nat → Bool` with
    `0 < |B|`. Using an explicit greedy maximal disjoint-translate packing `greedyPack`, we construct
    `T ⊆ A` satisfying `|T| * |B| ≤ |A + B|` and `A ⊆ T + (B - B)` mod `N`, together with the
    doubling corollary (`|A + B| ≤ K * |B| → |T| ≤ K`) and an explicit non-vacuity witness.
-/

namespace Erdos142.RuzsaCovering

/-! ### Part 1: Finite Counting, Modular Arithmetic & Sum/Difference Sets -/

def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + if p k then 1 else 0

def setCard (N : Nat) (A : Nat → Bool) : Nat :=
  countBelow A N

theorem countBelow_congr {p q : Nat → Bool} :
    ∀ k, (∀ x, x < k → p x = q x) → countBelow p k = countBelow q k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [countBelow]
    rw [countBelow_congr k (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]

theorem countBelow_mono {p q : Nat → Bool} :
    ∀ k, (∀ x, x < k → p x = true → q x = true) → countBelow p k <= countBelow q k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    simp only [countBelow]
    have ih := countBelow_mono k (fun x hx => h x (Nat.lt_succ_of_lt hx))
    cases hpk : p k
    · simp
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · have hqk := h k (Nat.lt_succ_self k) hpk
      simp [hqk]
      exact ih

theorem countBelow_disj_or {p q : Nat → Bool} :
    ∀ k, (∀ x, x < k → p x = true → q x = false) →
      countBelow (fun x => p x || q x) k = countBelow p k + countBelow q k
  | 0, _ => by simp [countBelow]
  | k + 1, hdisj => by
    simp only [countBelow]
    rw [countBelow_disj_or k (fun x hx => hdisj x (Nat.lt_succ_of_lt hx))]
    by_cases hpk : p k = true
    · have hqk := hdisj k (Nat.lt_succ_self k) hpk
      simp [hpk, hqk]
      omega
    · have hpkf : p k = false := by
        cases h : p k
        · rfl
        · exact absurd h hpk
      simp [hpkf]
      omega

private theorem nat_beq_refl : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_beq_false_of_ne : ∀ a b : Nat, a ≠ b → (a == b) = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_beq_false_of_ne a b (fun hab => h (congrArg Nat.succ hab))

private theorem eq_of_nat_beq_true : ∀ a b : Nat, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (eq_of_nat_beq_true a b h)

theorem countBelow_insert_new (p : Nat → Bool) (x0 : Nat) :
    ∀ k, x0 < k → p x0 = false →
      countBelow (fun x => p x || (x == x0)) k = countBelow p k + 1
  | 0, hlt, _ => absurd hlt (Nat.not_lt_zero x0)
  | k + 1, hlt, hpx => by
    simp only [countBelow]
    by_cases heq : k = x0
    · subst heq
      have hsame : ∀ x, x < k → (p x || (x == k)) = p x := by
        intro x hx
        have hne : (x == k) = false := nat_beq_false_of_ne x k (Nat.ne_of_lt hx)
        rw [hne, Bool.or_false]
      rw [countBelow_congr k hsame]
      have hkk : (k == k) = true := nat_beq_refl k
      simp only [hkk, Bool.or_true, hpx]
      rfl
    · have hlt2 : x0 < k := by omega
      have hne : (k == x0) = false := nat_beq_false_of_ne k x0 heq
      rw [countBelow_insert_new p x0 k hlt2 hpx]
      simp only [hne, Bool.or_false]
      omega

theorem exists_of_countBelow_pos (p : Nat → Bool) :
    ∀ k, 0 < countBelow p k → ∃ y, y < k ∧ p y = true
  | 0, h => by simp [countBelow] at h
  | k + 1, h => by
    simp only [countBelow] at h
    cases hpk : p k
    · simp [hpk] at h
      match exists_of_countBelow_pos p k h with
      | ⟨y, hy, hp⟩ => exact ⟨y, Nat.lt_succ_of_lt hy, hp⟩
    · exact ⟨k, Nat.lt_succ_self k, hpk⟩

def subMod (N x y : Nat) : Nat :=
  (x + (N - y % N)) % N

theorem subMod_lt (N x y : Nat) (hN : 0 < N) : subMod N x y < N :=
  Nat.mod_lt _ hN

theorem add_subMod_eq (N x y : Nat) (hN : 0 < N) (hx : x < N) :
    (y + subMod N x y) % N = x := by
  unfold subMod
  have hy : y % N < N := Nat.mod_lt y hN
  have h1 : (y + (x + (N - y % N)) % N) % N = (y % N + (x + (N - y % N))) % N := by
    calc (y + (x + (N - y % N)) % N) % N
        = (y % N + (x + (N - y % N)) % N % N) % N := Nat.add_mod _ _ _
      _ = (y % N + (x + (N - y % N)) % N) % N := by rw [Nat.mod_mod]
      _ = ((y % N) % N + (x + (N - y % N)) % N) % N := by rw [Nat.mod_mod]
      _ = (y % N + (x + (N - y % N))) % N := (Nat.add_mod _ _ _).symm
  rw [h1]
  have h2 : y % N + (x + (N - y % N)) = x + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem subMod_add_eq (N y d : Nat) (hN : 0 < N) (hd : d < N) :
    subMod N ((y + d) % N) y = d := by
  unfold subMod
  have hy : y % N < N := Nat.mod_lt y hN
  have h1 : ((y + d) % N + (N - y % N)) % N = (y % N + (d + (N - y % N))) % N := by
    calc ((y + d) % N + (N - y % N)) % N
        = ((y + d) % N % N + (N - y % N) % N) % N := Nat.add_mod _ _ _
      _ = ((y + d) % N + (N - y % N) % N) % N := by rw [Nat.mod_mod]
      _ = (y + d + (N - y % N)) % N := (Nat.add_mod _ _ _).symm
      _ = (y + (d + (N - y % N))) % N := by rw [Nat.add_assoc]
      _ = (y % N + (d + (N - y % N)) % N) % N := Nat.add_mod _ _ _
      _ = ((y % N) % N + (d + (N - y % N)) % N) % N := by rw [Nat.mod_mod]
      _ = (y % N + (d + (N - y % N))) % N := (Nat.add_mod _ _ _).symm
  rw [h1]
  have h2 : y % N + (d + (N - y % N)) = d + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-- Modular shift rotation preserves `countBelow q N`. -/
theorem countBelow_shift_split (q : Nat → Bool) (N s : Nat) (hs : s <= N) :
    ∀ m, m <= N →
      countBelow (fun x => q ((x + s) % N)) m =
        if m <= N - s then countBelow (fun x => q (x + s)) m
        else countBelow (fun x => q (x + s)) (N - s) + countBelow q (m - (N - s))
  | 0, _ => by simp [countBelow]
  | m + 1, hm => by
    have ih := countBelow_shift_split q N s hs m (Nat.le_of_lt hm)
    simp only [countBelow]
    rw [ih]
    by_cases h1 : m + 1 <= N - s
    · have h2 : m <= N - s := by omega
      have hlt : m + s < N := by omega
      simp only [h1, h2, ite_true, Nat.mod_eq_of_lt hlt]
    · by_cases h2 : m <= N - s
      · have heq : m = N - s := by omega
        have hmod : (m + s) % N = 0 := by
          have hms : m + s = N := by omega
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h1, h2, ite_true, ite_false, hmod, hdiff, countBelow, Nat.zero_add]
        rw [heq]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m + s - N := by
          have heq : m + s = (m + s - N) + N := by omega
          calc (m + s) % N
              = ((m + s - N) + N) % N := congrArg (· % N) heq
            _ = (m + s - N) % N := Nat.add_mod_right _ _
            _ = m + s - N := Nat.mod_eq_of_lt hlt_d
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h1, h2, ite_false, hmod, hdiff, hidx, countBelow, Nat.add_assoc]

theorem countBelow_add_shift (q : Nat → Bool) (s : Nat) :
    ∀ k, countBelow q (s + k) = countBelow q s + countBelow (fun x => q (x + s)) k
  | 0 => by simp [countBelow]
  | k + 1 => by
    have heq : s + (k + 1) = (s + k) + 1 := by omega
    rw [heq]
    simp only [countBelow]
    rw [countBelow_add_shift q s k, Nat.add_comm s k, Nat.add_assoc]

theorem countBelow_mod_shift_eq (q : Nat → Bool) (N s : Nat) (hs : s <= N) :
    countBelow (fun x => q ((x + s) % N)) N = countBelow q N := by
  have h1 := countBelow_shift_split q N s hs N (Nat.le_refl N)
  rw [h1]
  by_cases hs0 : s = 0
  · subst hs0
    simp [Nat.sub_zero]
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp [hnot, hdiff]
    have h2 := countBelow_add_shift q s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega

theorem setCard_subMod_eq (N k : Nat) (B : Nat → Bool) :
    setCard N (fun y => B (subMod N y k)) = setCard N B := by
  unfold setCard subMod
  exact countBelow_mod_shift_eq B N (N - k % N) (Nat.sub_le N (k % N))

def existsBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => existsBelow p k || p k

theorem existsBelow_eq_true (p : Nat → Bool) :
    ∀ k, existsBelow p k = true ↔ ∃ y, y < k ∧ p y = true
  | 0 => by simp [existsBelow]
  | k + 1 => by
    simp only [existsBelow, Bool.or_eq_true]
    rw [existsBelow_eq_true p k]
    constructor
    · intro h
      match h with
      | Or.inl ⟨y, hy, hp⟩ => exact ⟨y, Nat.lt_succ_of_lt hy, hp⟩
      | Or.inr hp => exact ⟨k, Nat.lt_succ_self k, hp⟩
    · intro ⟨y, hy, hp⟩
      by_cases heq : y = k
      · subst heq
        exact Or.inr hp
      · exact Or.inl ⟨y, by omega, hp⟩

theorem existsBelow_eq_false (p : Nat → Bool) (k : Nat) :
    existsBelow p k = false ↔ ∀ y, y < k → p y = false := by
  constructor
  · intro hf y hy
    cases hpy : p y
    · rfl
    · have ht : existsBelow p k = true := (existsBelow_eq_true p k).mpr ⟨y, hy, hpy⟩
      rw [hf] at ht
      contradiction
  · intro hall
    cases he : existsBelow p k
    · rfl
    · match (existsBelow_eq_true p k).mp he with
      | ⟨y, hy, hpy⟩ =>
        rw [hall y hy] at hpy
        contradiction

/-- Sumset `A + B` on `Z / N Z`: `z ∈ A + B ↔ ∃ a < N, A a ∧ B (subMod N z a)`. -/
def sumSet (N : Nat) (A B : Nat → Bool) (z : Nat) : Bool :=
  existsBelow (fun a => A a && B (subMod N z a)) N

theorem sumSet_iff (N : Nat) (A B : Nat → Bool) (z : Nat) :
    sumSet N A B z = true ↔ ∃ a, a < N ∧ A a = true ∧ B (subMod N z a) = true := by
  unfold sumSet
  rw [existsBelow_eq_true]
  constructor
  · intro ⟨a, ha, h⟩
    simp [Bool.and_eq_true] at h
    exact ⟨a, ha, h.1, h.2⟩
  · intro ⟨a, ha, h1, h2⟩
    exact ⟨a, ha, by simp [h1, h2]⟩

/-- Difference set `B1 - B2` on `Z / N Z`: `d ∈ B1 - B2 ↔ ∃ y < N, B2 y ∧ B1 ((y + d) % N)`. -/
def diffSet (N : Nat) (B1 B2 : Nat → Bool) (d : Nat) : Bool :=
  existsBelow (fun y => B2 y && B1 ((y + d) % N)) N

theorem diffSet_iff (N : Nat) (B1 B2 : Nat → Bool) (d : Nat) :
    diffSet N B1 B2 d = true ↔ ∃ y, y < N ∧ B2 y = true ∧ B1 ((y + d) % N) = true := by
  unfold diffSet
  rw [existsBelow_eq_true]
  constructor
  · intro ⟨y, hy, h⟩
    simp [Bool.and_eq_true] at h
    exact ⟨y, hy, h.1, h.2⟩
  · intro ⟨y, hy, h1, h2⟩
    exact ⟨y, hy, by simp [h1, h2]⟩

/-! ### Part 2: Constructive Greedy Disjoint-Translate Packing -/

/-- State `(T, cov)` of the greedy maximal disjoint-translate packing of `A` by `B`. -/
def greedyPack (N : Nat) (A B : Nat → Bool) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (fun _ => false, fun _ => false)
  | k + 1 =>
    let st := greedyPack N A B k
    let T := st.1
    let cov := st.2
    if A k && !existsBelow (fun b => B b && cov ((k + b) % N)) N then
      (fun x => T x || (x == k), fun y => cov y || B (subMod N y k))
    else
      (T, cov)

/-- Monotonicity of `cov` across steps `k -> k + 1`. -/
theorem greedyPack_cov_mono (N : Nat) (A B : Nat → Bool) (k y : Nat)
    (h : (greedyPack N A B k).2 y = true) :
    (greedyPack N A B (k + 1)).2 y = true := by
  simp only [greedyPack]
  split
  · simp [h]
  · exact h

theorem greedyPack_cov_mono_le (N : Nat) (A B : Nat → Bool) (y : Nat) :
    ∀ k m, k <= m → (greedyPack N A B k).2 y = true → (greedyPack N A B m).2 y = true := by
  intro k m hle
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact id
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq
      exact id
    · intro h
      exact greedyPack_cov_mono N A B m y (ih (by omega) h)

/-- Master inductive invariant of `greedyPack N A B m` for all `m <= N`:
    1. `T_m ⊆ A ∩ [0, m)`
    2. `∀ y < N, cov_m y = true → ∃ t < N, T_m t = true ∧ B (subMod N y t) = true`
    3. `setCard N cov_m = setCard N T_m * setCard N B`
    4. `∀ a < m, A a = true → ∃ b < N, B b = true ∧ cov_m ((a + b) % N) = true`. -/
theorem greedyPack_inv (N : Nat) (A B : Nat → Bool) (hN : 0 < N) (hB : 0 < setCard N B) :
    ∀ m, m <= N →
      let T := (greedyPack N A B m).1
      let cov := (greedyPack N A B m).2
      (∀ x, T x = true → x < m ∧ A x = true) ∧
      (∀ y, y < N → cov y = true → ∃ t, t < N ∧ T t = true ∧ B (subMod N y t) = true) ∧
      setCard N cov = setCard N T * setCard N B ∧
      (∀ a, a < m → A a = true → ∃ b, b < N ∧ B b = true ∧ cov ((a + b) % N) = true)
  | 0, _ => by
    have hz : ∀ n, countBelow (fun _ => false) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => simp [countBelow, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [greedyPack] at hx
    · intro y _ hy
      simp [greedyPack] at hy
    · unfold setCard
      simp [greedyPack, hz]
    · intro a ha
      omega
  | k + 1, hk => by
    have ih := greedyPack_inv N A B hN hB k (Nat.le_of_lt hk)
    dsimp only at ih ⊢
    let T := (greedyPack N A B k).1
    let cov := (greedyPack N A B k).2
    have hT_sub := ih.1
    have hcov_wit := ih.2.1
    have hcard := ih.2.2.1
    have hcover := ih.2.2.2
    simp only [greedyPack]
    by_cases hcond : (A k && !existsBelow (fun b => B b && (greedyPack N A B k).2 ((k + b) % N)) N) = true
    · simp only [hcond, ite_true]
      simp [Bool.and_eq_true] at hcond
      have hAk : A k = true := hcond.1
      have hdisj_b : ∀ b, b < N → (B b && cov ((k + b) % N)) = false :=
        (existsBelow_eq_false _ N).mp hcond.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- (1) T' ⊆ A ∩ [0, k+1)
        intro x hx
        rw [Bool.or_eq_true] at hx
        match hx with
        | Or.inl htx =>
          have h1 := hT_sub x htx
          exact ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
        | Or.inr heqb =>
          have heq : x = k := eq_of_nat_beq_true x k heqb
          subst x
          exact ⟨Nat.lt_succ_self k, hAk⟩
      · -- (2) cov' witness in T'
        intro y hy hcy
        rw [Bool.or_eq_true] at hcy
        match hcy with
        | Or.inl h1 =>
          match hcov_wit y hy h1 with
          | ⟨t, ht, htt, hbt⟩ => exact ⟨t, ht, by simp only [htt, Bool.true_or], hbt⟩
        | Or.inr h2 =>
          exact ⟨k, hk, by simp only [nat_beq_refl, Bool.or_true], h2⟩
      · -- (3) Exact disjoint-union cardinality: |cov'| = (|T| + 1) * |B|
        have hTk_false : T k = false := by
          cases htk : T k
          · rfl
          · have hlt := (hT_sub k htk).1
            omega
        have hT_card : setCard N (fun x => T x || (x == k)) = setCard N T + 1 :=
          countBelow_insert_new T k N hk hTk_false
        have hdisj_y : ∀ y, y < N → cov y = true → B (subMod N y k) = false := by
          intro y hy hcy
          have hb_lt : subMod N y k < N := subMod_lt N y k hN
          have hadd := add_subMod_eq N y k hN hy
          have hf := hdisj_b (subMod N y k) hb_lt
          rw [hadd, hcy] at hf
          simpa using hf
        have hcov_card : setCard N (fun y => cov y || B (subMod N y k)) =
                         setCard N cov + setCard N (fun y => B (subMod N y k)) :=
          countBelow_disj_or N hdisj_y
        change setCard N (fun y => cov y || B (subMod N y k)) =
               setCard N (fun x => T x || (x == k)) * setCard N B
        rw [hcov_card, setCard_subMod_eq, hcard, hT_card, Nat.succ_mul]
      · -- (4) Every a < k+1 in A is covered
        intro a ha hAa
        by_cases heq : a = k
        · subst a
          match exists_of_countBelow_pos B N hB with
          | ⟨b0, hb0_lt, hb0⟩ =>
            refine ⟨b0, hb0_lt, hb0, ?_⟩
            have hsub := subMod_add_eq N k b0 hN hb0_lt
            simp [hsub, hb0]
        · have ha_lt : a < k := by omega
          match hcover a ha_lt hAa with
          | ⟨b, hb_lt, hb, hcb⟩ => exact ⟨b, hb_lt, hb, by simp [hcb]⟩
    · simp only [hcond]
      refine ⟨?_, hcov_wit, hcard, ?_⟩
      · intro x hx
        have h1 := hT_sub x hx
        exact ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
      · intro a ha hAa
        by_cases heq : a = k
        · subst a
          have hex : existsBelow (fun b => B b && cov ((k + b) % N)) N = true := by
            cases he : existsBelow (fun b => B b && cov ((k + b) % N)) N
            · exfalso
              apply hcond
              change (A k && !existsBelow (fun b => B b && cov ((k + b) % N)) N) = true
              simp [hAa, he]
            · rfl
          match (existsBelow_eq_true _ N).mp hex with
          | ⟨b, hb_lt, hbc⟩ =>
            simp [Bool.and_eq_true] at hbc
            exact ⟨b, hb_lt, hbc.1, hbc.2⟩
        · exact hcover a (by omega) hAa

/-! ### Part 3: Main Constructive Ruzsa Covering Theorems -/

/-- **CONSTRUCTIVE RUZSA COVERING LEMMA ON `Z / N Z` (ZERO CHOICE AXIOMS)**:
    For every `N > 0` and every `A, B : Nat → Bool` with `0 < |B|`, the explicit greedy packing
    `T = (greedyPack N A B N).1` satisfies:
      (1) `T ⊆ A`
      (2) `|T| * |B| <= |A + B|`
      (3) `∀ a < N, A a = true → ∃ t < N, T t = true ∧ diffSet N B B (subMod N a t) = true`
          (i.e. `A ⊆ T + (B - B)` mod `N`). -/
theorem ruzsa_covering_lemma (N : Nat) (A B : Nat → Bool)
    (hN : 0 < N) (hB : 0 < setCard N B) :
    let T := (greedyPack N A B N).1
    (∀ x, x < N → T x = true → A x = true) ∧
    setCard N T * setCard N B <= setCard N (sumSet N A B) ∧
    (∀ a, a < N → A a = true →
      ∃ t, t < N ∧ T t = true ∧ diffSet N B B (subMod N a t) = true) := by
  have hinv := greedyPack_inv N A B hN hB N (Nat.le_refl N)
  dsimp only at hinv ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hx
    exact (hinv.1 x hx).2
  · rw [← hinv.2.2.1]
    unfold setCard
    apply countBelow_mono N
    intro y hy hcy
    match hinv.2.1 y hy hcy with
    | ⟨t, ht, htt, hbt⟩ =>
      rw [sumSet_iff]
      exact ⟨t, ht, (hinv.1 t htt).2, hbt⟩
  · intro a ha hAa
    match hinv.2.2.2 a ha hAa with
    | ⟨b1, hb1_lt, hb1, hcov_ab⟩ =>
      have hy_lt : (a + b1) % N < N := Nat.mod_lt _ hN
      match hinv.2.1 ((a + b1) % N) hy_lt hcov_ab with
      | ⟨t, ht, htt, hb2⟩ =>
        refine ⟨t, ht, htt, ?_⟩
        rw [diffSet_iff]
        -- Witness y = b1 ∈ B: ((b1 + subMod N a t) % N) = subMod N ((a + b1) % N) t ∈ B.
        refine ⟨b1, hb1_lt, hb1, ?_⟩
        have heq : (b1 + subMod N a t) % N = subMod N ((a + b1) % N) t := by
          unfold subMod
          calc (b1 + (a + (N - t % N)) % N) % N
              = (b1 % N + (a + (N - t % N)) % N % N) % N := Nat.add_mod _ _ _
            _ = (b1 % N + (a + (N - t % N)) % N) % N := by rw [Nat.mod_mod]
            _ = (b1 + (a + (N - t % N))) % N := (Nat.add_mod _ _ _).symm
            _ = ((a + b1) + (N - t % N)) % N := congrArg (· % N) (by omega)
            _ = ((a + b1) % N + (N - t % N) % N) % N := Nat.add_mod _ _ _
            _ = (((a + b1) % N) % N + (N - t % N) % N) % N := by rw [Nat.mod_mod]
            _ = ((a + b1) % N + (N - t % N)) % N := (Nat.add_mod _ _ _).symm
        rw [heq]
        exact hb2

/-- **DOUBLING COROLLARY**:
    If `|A + B| <= K * |B|` and `0 < |B|`, then `|T| <= K` and `A ⊆ T + (B - B)`. -/
theorem ruzsa_covering_of_doubling (N K : Nat) (A B : Nat → Bool)
    (hN : 0 < N) (hB : 0 < setCard N B)
    (hdoub : setCard N (sumSet N A B) <= K * setCard N B) :
    let T := (greedyPack N A B N).1
    (∀ x, x < N → T x = true → A x = true) ∧
    setCard N T <= K ∧
    (∀ a, a < N → A a = true →
      ∃ t, t < N ∧ T t = true ∧ diffSet N B B (subMod N a t) = true) := by
  have hcov := ruzsa_covering_lemma N A B hN hB
  dsimp only at hcov ⊢
  refine ⟨hcov.1, ?_, hcov.2.2⟩
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hcov.2.1 hdoub) hB

/-- Non-vacuity witness for `ruzsa_covering_of_doubling`: in `Z / 6 Z` with `A = {0, 1, 2}`,
    `B = {0, 1}`, and `K = 2`, we have `0 < 6`, `|B| = 2 > 0`, and `|A + B| = 4 <= 2 * 2`. -/
theorem nonvacuity_ruzsa_covering_of_doubling :
    let A : Nat → Bool := fun x => x < 3
    let B : Nat → Bool := fun x => x < 2
    0 < 6 ∧ 0 < setCard 6 B ∧ setCard 6 (sumSet 6 A B) <= 2 * setCard 6 B := by
  decide

end Erdos142.RuzsaCovering
