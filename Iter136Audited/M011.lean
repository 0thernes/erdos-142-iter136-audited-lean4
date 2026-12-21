set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M011 — Plünnecke–Ruzsa Inequality on `Z / N Z` via Petridis's Proof

- **Original atlas filename:** `PlunneckeRuzsaCore.lean`
- **Namespace:** `Erdos142.PlunneckeRuzsa`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4.36.0 tactic and elaboration drift (eager `simp`
cancellations in `countBelow_mono`, `Decidable`-dependent `cases` generalization in
`countBelow_split_mask` and `countBelow_or_eq`, one-line `have ... := by ...; ...`
semicolon scoping, `Nat.add_mod` / `Nat.mod_mod` rewrite targeting, `let`-binding
unfolding in `bestMaskBelow_spec` / `petridis_core_aux` / `petridis_core_inequality`,
and `setCard` vs `countBelow` syntactic matching in `ruzsa_sumset_triangle`). No
mathematical defects were found in any of the 37 original theorem statements. All 37
original theorems are preserved verbatim without weakening and verified in standalone
zero-import Lean 4.36.0 Core, accompanied by a non-vacuity sanity check
(`nonvacuity_plunnecke_ruzsa`).

**Exact formal boundary:** This module unconditionally formalizes classical finite
additive-combinatorics results on the cyclic group `Z / N Z` (Plünnecke 1970;
Ruzsa 1989; Petridis 2012):
1. Finite counting, injection cardinality bounds, modular subtraction `subMod`,
   shift invariance, sumsets `sumSet`, and difference sets `diffSet` on `Z / N Z`.
2. Explicit finite bitmask enumeration constructing a Petridis minimizer `X0 ⊆ A`
   minimizing `|X0 + B| / |X0|` over all non-empty `Y ⊆ A`
   (`petridis_minimizer_exists`).
3. Petridis's core inequality `|X0 + B + C| * |X0| <= |X0 + B| * |X0 + C|`
   (`petridis_core_inequality`) and iterated Plünnecke sumset growth
   `|X0 + k B| <= K ^ k * |X0|` (`plunnecke_iterated_sumset`).
4. Sumset-form Ruzsa triangle inequality `|X| * |U - V| <= |X + U| * |X + V|`
   (`ruzsa_sumset_triangle`) and the full Plünnecke–Ruzsa inequality
   `|m B - n B| <= K ^ (m + n) * |A|` whenever `0 < N`, `0 < |A|`, and
   `|A + B| <= K * |A|` (`plunnecke_ruzsa_mB_minus_nB`).
This formalizes the finite cyclic-group case `Z / N Z` for integer doubling constant
`K : Nat`; general abelian groups and rational doubling constants are not formalized here.
-/

namespace Erdos142.PlunneckeRuzsa

/-! ### Part 1: Finite Counting, Injection, & Modular Arithmetic on `Z / N Z` -/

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

theorem countBelow_split_mask (p q : Nat → Bool) :
    ∀ k, countBelow p k =
         countBelow (fun x => p x && q x) k + countBelow (fun x => p x && !q x) k
  | 0 => by simp [countBelow]
  | k + 1 => by
    simp only [countBelow]
    rw [countBelow_split_mask p q k]
    rcases Bool.eq_false_or_eq_true (p k) with hpk | hpk <;>
      rcases Bool.eq_false_or_eq_true (q k) with hqk | hqk <;>
      simp [hpk, hqk] <;>
      omega

theorem countBelow_or_eq (p q : Nat → Bool) :
    ∀ k, countBelow (fun x => p x || q x) k =
         countBelow p k + countBelow (fun x => !p x && q x) k
  | 0 => by simp [countBelow]
  | k + 1 => by
    simp only [countBelow]
    rw [countBelow_or_eq p q k]
    rcases Bool.eq_false_or_eq_true (p k) with hpk | hpk <;>
      rcases Bool.eq_false_or_eq_true (q k) with hqk | hqk <;>
      simp [hpk, hqk] <;>
      omega

theorem countBelow_const_false : ∀ k, countBelow (fun _ => false) k = 0
  | 0 => rfl
  | k + 1 => by simp [countBelow, countBelow_const_false k]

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

theorem countBelow_pos_of_mem {p : Nat → Bool} {x0 : Nat} :
    ∀ k, x0 < k → p x0 = true → 0 < countBelow p k
  | 0, h, _ => absurd h (Nat.not_lt_zero x0)
  | k + 1, h, hx => by
    simp only [countBelow]
    by_cases heq : x0 = k
    · subst heq
      simp [hx]
    · have ih := countBelow_pos_of_mem k (by omega) hx
      omega

theorem countBelow_erase_eq (q : Nat → Bool) (z0 : Nat) :
    ∀ M, z0 < M → q z0 = true →
      countBelow q M = countBelow (fun z => if z == z0 then false else q z) M + 1
  | 0, hlt, _ => absurd hlt (Nat.not_lt_zero z0)
  | M + 1, hlt, hq => by
    simp only [countBelow]
    by_cases heq : M = z0
    · subst heq
      have hsame : ∀ z, z < M → (if z == M then false else q z) = q z := by
        intro z hz
        have hne : z ≠ M := by omega
        simp [hne]
      rw [countBelow_congr M hsame]
      simp [hq]
    · have hne : M ≠ z0 := heq
      rw [countBelow_erase_eq q z0 M (by omega) hq]
      simp [hne]
      omega

theorem countBelow_le_of_inj_aux (p : Nat → Bool) (φ : Nat → Nat) (M : Nat) :
    ∀ k (q : Nat → Bool),
      (∀ x, x < k → p x = true → φ x < M ∧ q (φ x) = true) →
      (∀ x y, x < k → y < k → p x = true → p y = true → φ x = φ y → x = y) →
      countBelow p k <= countBelow q M
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, q, hmem, hinj => by
    simp only [countBelow]
    cases hpk : p k
    · simp
      exact countBelow_le_of_inj_aux p φ M k q
        (fun x hx hpx => hmem x (Nat.lt_succ_of_lt hx) hpx)
        (fun x y hx hy hpx hpy heq =>
          hinj x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy) hpx hpy heq)
    · simp
      have hk_img := hmem k (Nat.lt_succ_self k) hpk
      let q' : Nat → Bool := fun z => if z == φ k then false else q z
      rw [countBelow_erase_eq q (φ k) M hk_img.1 hk_img.2]
      have hih : countBelow p k <= countBelow q' M :=
        countBelow_le_of_inj_aux p φ M k q'
          (fun x hx hpx => by
            have hx_img := hmem x (Nat.lt_succ_of_lt hx) hpx
            have hneq : φ x ≠ φ k := by
              intro heq
              have hxk := hinj x k (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self k) hpx hpk heq
              omega
            exact ⟨hx_img.1, by simp [q', hneq, hx_img.2]⟩)
          (fun x y hx hy hpx hpy heq =>
            hinj x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy) hpx hpy heq)
      exact Nat.add_le_add_right hih 1

theorem countBelow_le_of_inj (p q : Nat → Bool) (φ : Nat → Nat) (M1 M2 : Nat)
    (hmem : ∀ x, x < M1 → p x = true → φ x < M2 ∧ q (φ x) = true)
    (hinj : ∀ x y, x < M1 → y < M1 → p x = true → p y = true → φ x = φ y → x = y) :
    countBelow p M1 <= countBelow q M2 :=
  countBelow_le_of_inj_aux p φ M2 M1 q hmem hinj

def subMod (N x y : Nat) : Nat :=
  (x + (N - y % N)) % N

theorem subMod_lt (N x y : Nat) (hN : 0 < N) : subMod N x y < N :=
  Nat.mod_lt _ hN

theorem add_subMod_eq (N x y : Nat) (hN : 0 < N) (hx : x < N) :
    (y + subMod N x y) % N = x := by
  unfold subMod
  have hy : y % N < N := Nat.mod_lt y hN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (y + (x + (N - y % N))) % N = (y % N + (x + (N - y % N))) % N := by
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : y % N + (x + (N - y % N)) = x + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem subMod_add_eq (N y d : Nat) (hN : 0 < N) (hd : d < N) :
    subMod N ((y + d) % N) y = d := by
  unfold subMod
  have hy : y % N < N := Nat.mod_lt y hN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (y + d + (N - y % N)) % N = (y % N + d + (N - y % N)) % N := by
    have ha : y + d + (N - y % N) = y + (d + (N - y % N)) := by omega
    have hb : y % N + d + (N - y % N) = y % N + (d + (N - y % N)) := by omega
    rw [ha, hb]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : y % N + d + (N - y % N) = d + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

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
      simp [h1, h2, Nat.mod_eq_of_lt hlt]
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
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_d]
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp [h1, h2, hmod, hdiff, hidx, countBelow, Nat.add_assoc]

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
    simp
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp [hnot, hdiff]
    have h2 := countBelow_add_shift q s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega

theorem setCard_subMod_eq (N c : Nat) (q : Nat → Bool) :
    setCard N (fun y => q (subMod N y c)) = setCard N q := by
  unfold setCard subMod
  exact countBelow_mod_shift_eq q N (N - c % N) (Nat.sub_le N (c % N))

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

def findWitness (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if existsBelow p k then findWitness p k else k

theorem findWitness_spec (p : Nat → Bool) :
    ∀ k, existsBelow p k = true → findWitness p k < k ∧ p (findWitness p k) = true
  | 0, h => by simp [existsBelow] at h
  | k + 1, h => by
    simp only [existsBelow, Bool.or_eq_true] at h
    simp only [findWitness]
    cases he : existsBelow p k
    · simp [he] at h ⊢
      exact h
    · simp
      have ih := findWitness_spec p k he
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

def sumSet (N : Nat) (A B : Nat → Bool) (z : Nat) : Bool :=
  existsBelow (fun a => A a && B (subMod N z a)) N

def diffSet (N : Nat) (A B : Nat → Bool) (d : Nat) : Bool :=
  existsBelow (fun y => B y && A ((y + d) % N)) N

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

theorem diffSet_iff (N : Nat) (A B : Nat → Bool) (d : Nat) :
    diffSet N A B d = true ↔ ∃ y, y < N ∧ B y = true ∧ A ((y + d) % N) = true := by
  unfold diffSet
  rw [existsBelow_eq_true]
  constructor
  · intro ⟨y, hy, h⟩
    simp [Bool.and_eq_true] at h
    exact ⟨y, hy, h.1, h.2⟩
  · intro ⟨y, hy, h1, h2⟩
    exact ⟨y, hy, by simp [h1, h2]⟩

theorem setCard_le_sumSet_left (N : Nat) (A B : Nat → Bool) (hN : 0 < N) (hB : 0 < setCard N B) :
    setCard N A <= setCard N (sumSet N A B) := by
  match exists_of_countBelow_pos B N hB with
  | ⟨b0, hb0_lt, hb0⟩ =>
    rw [← setCard_subMod_eq N b0 A]
    unfold setCard
    apply countBelow_mono N
    intro z hz ha
    rw [sumSet_iff]
    refine ⟨subMod N z b0, subMod_lt N z b0 hN, ha, ?_⟩
    have hrec : subMod N z (subMod N z b0) = b0 := by
      have h1 := add_subMod_eq N z b0 hN hz
      rw [Nat.add_comm] at h1
      have h2 := subMod_add_eq N (subMod N z b0) b0 hN hb0_lt
      rw [h1] at h2
      exact h2
    rw [hrec]
    exact hb0

theorem setCard_le_sumSet_right (N : Nat) (A B : Nat → Bool) (hN : 0 < N) (hA : 0 < setCard N A) :
    setCard N B <= setCard N (sumSet N A B) := by
  have _ := hN
  match exists_of_countBelow_pos A N hA with
  | ⟨a0, ha0_lt, ha0⟩ =>
    rw [← setCard_subMod_eq N a0 B]
    unfold setCard
    apply countBelow_mono N
    intro z _ hb
    rw [sumSet_iff]
    exact ⟨a0, ha0_lt, ha0, hb⟩

/-! ### Part 2: Explicit Finite-Bitmask Petridis Minimizer -/

/-- Decode bitmask `m : Nat` restricted to `A` as a subset `maskSub A m ⊆ A`. -/
def maskSub (A : Nat → Bool) (m : Nat) (x : Nat) : Bool :=
  A x && ((m >>> x) % 2 == 1)

/-- Encode any subset `Y : Nat → Bool` on `{0, ..., k - 1}` into a bitmask `< 2^k`. -/
def encodeMask (Y : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeMask Y k + if Y k then 2 ^ k else 0

theorem encodeMask_lt (Y : Nat → Bool) : ∀ k, encodeMask Y k < 2 ^ k
  | 0 => by simp [encodeMask]
  | k + 1 => by
    simp only [encodeMask, Nat.pow_succ]
    have ih := encodeMask_lt Y k
    cases Y k <;> simp <;> omega

theorem encodeMask_bit (Y : Nat → Bool) :
    ∀ k x, x < k → ((encodeMask Y k >>> x) % 2 == 1) = Y x
  | 0, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, x, hx => by
    simp only [encodeMask, Nat.shiftRight_eq_div_pow]
    by_cases heq : x = k
    · subst heq
      have hlt : encodeMask Y x < 2 ^ x := encodeMask_lt Y x
      have hp : 0 < 2 ^ x := Nat.two_pow_pos x
      cases hy : Y x
      · simp [Nat.div_eq_of_lt hlt]
      · simp
        have hdiv : (encodeMask Y x + 2 ^ x) / 2 ^ x = 1 := by
          rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hlt]
        rw [hdiv]
    · have hlt : x < k := by omega
      have ih := encodeMask_bit Y k x hlt
      simp only [Nat.shiftRight_eq_div_pow] at ih
      cases hy : Y k
      · simp
        exact ih
      · simp
        have hsplit : 2 ^ k = 2 * 2 ^ (k - 1 - x) * 2 ^ x := by
          have hexp : k = (k - 1 - x) + 1 + x := by omega
          conv => lhs; rw [hexp]
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
          grind
        have hdiv : (encodeMask Y k + 2 ^ k) / 2 ^ x = encodeMask Y k / 2 ^ x + 2 * 2 ^ (k - 1 - x) := by
          rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos x)]
        rw [hdiv, Nat.add_mul_mod_self_left]
        exact ih

/-- Best ratio comparison between two masks `m1, m2`: prefers non-empty with smaller `|X+B|/|X|`. -/
def betterMask (N : Nat) (A B : Nat → Bool) (m1 m2 : Nat) : Nat :=
  let c1 := setCard N (maskSub A m1)
  let c2 := setCard N (maskSub A m2)
  if c2 == 0 then m1
  else if c1 == 0 then m2
  else if setCard N (sumSet N (maskSub A m2) B) * c1 < setCard N (sumSet N (maskSub A m1) B) * c2 then m2
  else m1

def bestMaskBelow (N : Nat) (A B : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => betterMask N A B (bestMaskBelow N A B k) k

theorem bestMaskBelow_spec (N : Nat) (A B : Nat → Bool) :
    ∀ k,
      (0 < setCard N (maskSub A (bestMaskBelow N A B k)) ∨ ∀ m, m < k → setCard N (maskSub A m) = 0) ∧
      (∀ m, m < k → 0 < setCard N (maskSub A m) →
        0 < setCard N (maskSub A (bestMaskBelow N A B k)) ∧
        setCard N (sumSet N (maskSub A (bestMaskBelow N A B k)) B) * setCard N (maskSub A m) <=
          setCard N (sumSet N (maskSub A m) B) * setCard N (maskSub A (bestMaskBelow N A B k)))
  | 0 => ⟨Or.inr (fun _ hm => absurd hm (Nat.not_lt_zero _)), fun _ hm _ => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1 => by
    have ih := bestMaskBelow_spec N A B k
    let m1 := bestMaskBelow N A B k
    let c1 := setCard N (maskSub A m1)
    let c2 := setCard N (maskSub A k)
    let s1 := setCard N (sumSet N (maskSub A m1) B)
    let s2 := setCard N (sumSet N (maskSub A k) B)
    simp only [bestMaskBelow, betterMask, beq_iff_eq]
    by_cases hc2 : c2 = 0
    · have hc2' : setCard N (maskSub A k) = 0 := hc2
      simp only [hc2', ite_true]
      refine ⟨?_, ?_⟩
      · match ih.1 with
        | Or.inl h => exact Or.inl h
        | Or.inr hz =>
          refine Or.inr (fun m hm => ?_)
          by_cases heq : m = k
          · subst heq
            exact hc2
          · exact hz m (by omega)
      · intro m hm hcm
        have hne : m ≠ k := by
          intro heq
          subst heq
          omega
        exact ih.2 m (by omega) hcm
    · have hc2_pos : 0 < c2 := Nat.pos_of_ne_zero hc2
      have hc2' : setCard N (maskSub A k) ≠ 0 := hc2
      simp only [hc2', ite_false]
      by_cases hc1 : c1 = 0
      · have hc1' : setCard N (maskSub A (bestMaskBelow N A B k)) = 0 := hc1
        simp only [hc1', ite_true]
        refine ⟨Or.inl hc2_pos, ?_⟩
        intro m hm hcm
        by_cases heq : m = k
        · subst heq
          exact ⟨hc2_pos, Nat.le_refl _⟩
        · have hpos1 := (ih.2 m (by omega) hcm).1
          omega
      · have hc1_pos : 0 < c1 := Nat.pos_of_ne_zero hc1
        have hc1' : setCard N (maskSub A (bestMaskBelow N A B k)) ≠ 0 := hc1
        simp only [hc1', ite_false]
        by_cases hlt : s2 * c1 < s1 * c2
        · have hlt' : setCard N (sumSet N (maskSub A k) B) * setCard N (maskSub A (bestMaskBelow N A B k)) <
              setCard N (sumSet N (maskSub A (bestMaskBelow N A B k)) B) * setCard N (maskSub A k) := hlt
          simp only [hlt', ite_true]
          refine ⟨Or.inl hc2_pos, ?_⟩
          intro m hm hcm
          by_cases heq : m = k
          · subst heq
            exact ⟨hc2_pos, Nat.le_refl _⟩
          · have hih_m := (ih.2 m (by omega) hcm).2
            -- Transitivity: s2/c2 < s1/c1 <= sm/cm -> s2 * cm <= sm * c2!
            refine ⟨hc2_pos, ?_⟩
            have hmul1 : s2 * setCard N (maskSub A m) * c1 <= s1 * setCard N (maskSub A m) * c2 := by
              have h1 : s2 * c1 <= s1 * c2 := Nat.le_of_lt hlt
              have h2 := Nat.mul_le_mul_right (setCard N (maskSub A m)) h1
              have hl : (s2 * c1) * setCard N (maskSub A m) = s2 * setCard N (maskSub A m) * c1 := by grind
              have hr : (s1 * c2) * setCard N (maskSub A m) = s1 * setCard N (maskSub A m) * c2 := by grind
              rw [hl, hr] at h2
              exact h2
            have hmul2 : s1 * setCard N (maskSub A m) * c2 <=
                         setCard N (sumSet N (maskSub A m) B) * c2 * c1 := by
              have h2 := Nat.mul_le_mul_right c2 hih_m
              have hr : (setCard N (sumSet N (maskSub A m) B) * c1) * c2 =
                        setCard N (sumSet N (maskSub A m) B) * c2 * c1 := by grind
              rw [hr] at h2
              exact h2
            exact Nat.le_of_mul_le_mul_right (Nat.le_trans hmul1 hmul2) hc1_pos
        · have hlt' : ¬ (setCard N (sumSet N (maskSub A k) B) * setCard N (maskSub A (bestMaskBelow N A B k)) <
              setCard N (sumSet N (maskSub A (bestMaskBelow N A B k)) B) * setCard N (maskSub A k)) := hlt
          simp only [hlt', ite_false]
          refine ⟨Or.inl hc1_pos, ?_⟩
          intro m hm hcm
          by_cases heq : m = k
          · subst heq
            exact ⟨hc1_pos, Nat.le_of_not_lt hlt⟩
          · exact ih.2 m (by omega) hcm

/-- **CONSTRUCTIVE PETRIDIS MINIMIZER EXISTENCE**:
    For any `N > 0`, `A, B` with `0 < |A|`, there exists a non-empty subset `X0 ⊆ A`
    minimizing `|X0 + B| / |X0|` over all non-empty `Y ⊆ A`. -/
theorem petridis_minimizer_exists (N : Nat) (A B : Nat → Bool) (hA : 0 < setCard N A) :
    ∃ X0 : Nat → Bool,
      (∀ x, x < N → X0 x = true → A x = true) ∧
      0 < setCard N X0 ∧
      (∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) → 0 < setCard N Y →
        setCard N (sumSet N X0 B) * setCard N Y <= setCard N (sumSet N Y B) * setCard N X0) := by
  let mStar := bestMaskBelow N A B (2 ^ N)
  let X0 := maskSub A mStar
  have hspec := bestMaskBelow_spec N A B (2 ^ N)
  have hmask_eq : ∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) →
      ∀ x, x < N → maskSub A (encodeMask Y N) x = Y x := by
    intro Y hYA x hx
    unfold maskSub
    rw [encodeMask_bit Y N x hx]
    cases hyx : Y x
    · simp
    · simp [hYA x hx hyx]
  have hA_mask : setCard N (maskSub A (encodeMask A N)) = setCard N A :=
    countBelow_congr N (hmask_eq A (fun _ _ h => h))
  have hX0_pos : 0 < setCard N X0 :=
    (hspec.2 (encodeMask A N) (encodeMask_lt A N) (by rw [hA_mask]; exact hA)).1
  refine ⟨X0, ?_, hX0_pos, ?_⟩
  · intro x _ hx
    unfold X0 maskSub at hx
    simp [Bool.and_eq_true] at hx
    exact hx.1
  · intro Y hYA hYpos
    have hY_card : setCard N (maskSub A (encodeMask Y N)) = setCard N Y :=
      countBelow_congr N (hmask_eq Y hYA)
    have hY_sum : setCard N (sumSet N (maskSub A (encodeMask Y N)) B) = setCard N (sumSet N Y B) := by
      apply countBelow_congr N
      intro z _
      unfold sumSet
      have hex_eq : ∀ k, k <= N →
          existsBelow (fun a => maskSub A (encodeMask Y N) a && B (subMod N z a)) k =
          existsBelow (fun a => Y a && B (subMod N z a)) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          simp only [existsBelow]
          rw [ih (Nat.le_of_lt hj), hmask_eq Y hYA j hj]
      exact hex_eq N (Nat.le_refl N)
    have hmin := (hspec.2 (encodeMask Y N) (encodeMask_lt Y N) (by rw [hY_card]; exact hYpos)).2
    rw [hY_card, hY_sum] at hmin
    exact hmin

/-! ### Part 3: Petridis (2012) Core Theorem & Plünnecke-Ruzsa Growth Bounds -/

/-- One-point step of Petridis's induction: adding a single element `c < N` to `C`. -/
theorem petridis_add_one (N c : Nat) (A B X0 C : Nat → Bool)
    (hN : 0 < N) (hc : c < N)
    (hX0_sub : ∀ x, x < N → X0 x = true → A x = true)
    (hmin : ∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) → 0 < setCard N Y →
      setCard N (sumSet N X0 B) * setCard N Y <= setCard N (sumSet N Y B) * setCard N X0)
    (hih : setCard N (sumSet N (sumSet N X0 B) C) * setCard N X0 <=
           setCard N (sumSet N X0 B) * setCard N (sumSet N X0 C)) :
    let C' := fun y => C y || (y == c)
    setCard N (sumSet N (sumSet N X0 B) C') * setCard N X0 <=
      setCard N (sumSet N X0 B) * setCard N (sumSet N X0 C') := by
  dsimp only
  let C' : Nat → Bool := fun y => C y || (y == c)
  let Z : Nat → Bool := fun x => X0 x && sumSet N X0 C ((x + c) % N)
  -- 1. Exact decomposition of `X0 + C'`:
  --    `z ∈ (X0 + C') \ (X0 + C) ↔ (z - c) ∈ X0 \ Z`!
  have hX0C'_eq : setCard N (sumSet N X0 C') =
      setCard N (sumSet N X0 C) + setCard N (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) := by
    have hstep1 : setCard N (sumSet N X0 C') =
        setCard N (fun z => sumSet N X0 C z || X0 (subMod N z c)) := by
      apply countBelow_congr N
      intro z hz
      cases h1 : sumSet N X0 C' z
      · cases h2 : (sumSet N X0 C z || X0 (subMod N z c))
        · rfl
        · simp [Bool.or_eq_true] at h2
          have ht : sumSet N X0 C' z = true := by
            rw [sumSet_iff]
            match h2 with
            | Or.inl hsc =>
              rw [sumSet_iff] at hsc
              match hsc with
              | ⟨a, ha, hXa, hC⟩ => exact ⟨a, ha, hXa, by simp [C', hC]⟩
            | Or.inr hX =>
              refine ⟨subMod N z c, subMod_lt N z c hN, hX, ?_⟩
              have hrec : subMod N z (subMod N z c) = c := by
                have ha := add_subMod_eq N z c hN hz
                rw [Nat.add_comm] at ha
                have hb := subMod_add_eq N (subMod N z c) c hN hc
                rw [ha] at hb
                exact hb
              simp [C', hrec]
          rw [ht] at h1
          contradiction
      · rw [sumSet_iff] at h1
        match h1 with
        | ⟨a, ha, hXa, hC'⟩ =>
          simp only [C', Bool.or_eq_true] at hC'
          match hC' with
          | Or.inl hC =>
            have hsc : sumSet N X0 C z = true := (sumSet_iff N X0 C z).mpr ⟨a, ha, hXa, hC⟩
            simp [hsc]
          | Or.inr heq =>
            simp at heq
            have ha_eq : a = subMod N z c := by
              have h1e := add_subMod_eq N z a hN hz
              rw [heq, Nat.add_comm] at h1e
              have h2e := subMod_add_eq N c a hN ha
              rw [h1e] at h2e
              exact h2e.symm
            rw [← ha_eq]
            simp [hXa]
    rw [hstep1]
    unfold setCard
    rw [countBelow_or_eq (sumSet N X0 C) (fun z => X0 (subMod N z c)) N]
    have hshift :
        countBelow (fun z => !sumSet N X0 C z && X0 (subMod N z c)) N =
        countBelow (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) N := by
      have hsub := setCard_subMod_eq N c (fun x => X0 x && !sumSet N X0 C ((x + c) % N))
      unfold setCard at hsub
      rw [← hsub]
      apply countBelow_congr N
      intro z hz
      have hadd := add_subMod_eq N z c hN hz
      rw [Nat.add_comm] at hadd
      rw [hadd, Bool.and_comm]
    rw [hshift]
  -- 2. Upper bound on `(X0 + B + C') \ (X0 + B + C)`:
  --    Every `z ∈ (X0 + B + C') \ (X0 + B + C)` has `(z - c) ∈ (X0 + B) \ (Z + B)`!
  have hX0BC'_le : setCard N (sumSet N (sumSet N X0 B) C') <=
      setCard N (sumSet N (sumSet N X0 B) C) +
      setCard N (fun u => sumSet N X0 B u && !sumSet N Z B u) := by
    have hstep1 : setCard N (sumSet N (sumSet N X0 B) C') <=
        setCard N (fun z => sumSet N (sumSet N X0 B) C z ||
                            (sumSet N X0 B (subMod N z c) && !sumSet N Z B (subMod N z c))) := by
      unfold setCard
      apply countBelow_mono N
      intro z hz hmem
      rw [sumSet_iff] at hmem
      match hmem with
      | ⟨u, hu, hX0B, hC'⟩ =>
        simp only [C', Bool.or_eq_true] at hC'
        match hC' with
        | Or.inl hC =>
          have h1 : sumSet N (sumSet N X0 B) C z = true := (sumSet_iff _ _ _ _).mpr ⟨u, hu, hX0B, hC⟩
          simp [h1]
        | Or.inr heq =>
          simp at heq
          have hu_eq : u = subMod N z c := by
            have h1e := add_subMod_eq N z u hN hz
            rw [heq, Nat.add_comm] at h1e
            have h2e := subMod_add_eq N c u hN hu
            rw [h1e] at h2e
            exact h2e.symm
          rw [← hu_eq]
          by_cases hZB : sumSet N Z B u = true
          · -- If u ∈ Z + B, then z = (u + c) % N ∈ X0 + B + C!
            rw [sumSet_iff] at hZB
            match hZB with
            | ⟨w, hw, hZw, hB_uw⟩ =>
              simp only [Z, Bool.and_eq_true] at hZw
              have hX0C := hZw.2
              rw [sumSet_iff] at hX0C
              match hX0C with
              | ⟨x1, hx1, hXx1, hC_wx⟩ =>
                -- Witness u1 = (x1 + subMod N u w) % N ∈ X0 + B, with z - u1 = (w + c) - x1 ∈ C!
                have hmem_old : sumSet N (sumSet N X0 B) C z = true := by
                  rw [sumSet_iff]
                  let b_step := subMod N u w
                  let c_step := subMod N ((w + c) % N) x1
                  let u1 := (x1 + b_step) % N
                  refine ⟨u1, Nat.mod_lt _ hN, ?_, ?_⟩
                  · rw [sumSet_iff]
                    refine ⟨x1, hx1, hXx1, ?_⟩
                    rw [subMod_add_eq N x1 b_step hN (subMod_lt N u w hN)]
                    exact hB_uw
                  · have hsub_eq : subMod N z u1 = c_step := by
                      -- Show (u1 + c_step) % N = z!
                      have hwc : (x1 + c_step) % N = (w + c) % N :=
                        add_subMod_eq N ((w + c) % N) x1 hN (Nat.mod_lt _ hN)
                      have hwb : (w + b_step) % N = u := add_subMod_eq N u w hN hu
                      have huz : (u + c) % N = z := by
                        have h1 := add_subMod_eq N z u hN hz
                        rw [heq] at h1
                        exact h1
                      have htot : (u1 + c_step) % N = z := by
                        unfold u1
                        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                        have hr1 : x1 + b_step + c_step = (x1 + c_step) + b_step := by omega
                        rw [hr1, Nat.add_mod, hwc, ← Nat.add_mod]
                        have hr2 : w + c + b_step = (w + b_step) + c := by omega
                        rw [hr2, Nat.add_mod (w + b_step), hwb, ← Nat.mod_eq_of_lt hu, ← Nat.add_mod, huz]
                      have hfin := subMod_add_eq N u1 c_step hN (subMod_lt N _ _ hN)
                      rw [htot] at hfin
                      exact hfin
                    rw [hsub_eq]
                    exact hC_wx
                simp [hmem_old]
          · have hZBf : sumSet N Z B u = false := by cases h : sumSet N Z B u <;> simp_all
            simp [hX0B, hZBf]
    have hstep2 :
        setCard N (fun z => sumSet N (sumSet N X0 B) C z ||
                            (sumSet N X0 B (subMod N z c) && !sumSet N Z B (subMod N z c))) <=
        setCard N (sumSet N (sumSet N X0 B) C) +
        setCard N (fun z => sumSet N X0 B (subMod N z c) && !sumSet N Z B (subMod N z c)) := by
      unfold setCard
      rw [countBelow_or_eq]
      apply Nat.add_le_add_left
      apply countBelow_mono N
      intro z _ h
      exact (Bool.and_eq_true _ _ |>.mp h).2
    rw [setCard_subMod_eq N c (fun u => sumSet N X0 B u && !sumSet N Z B u)] at hstep2
    exact Nat.le_trans hstep1 hstep2
  -- 3. Combine Petridis minimality of X0 against Z ⊆ X0 ⊆ A!
  have hX0_split : setCard N X0 = setCard N Z + setCard N (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) :=
    countBelow_split_mask X0 (fun x => sumSet N X0 C ((x + c) % N)) N
  have hZB_sub : ∀ u, u < N → sumSet N Z B u = true → sumSet N X0 B u = true := by
    intro u _ hu
    rw [sumSet_iff] at hu ⊢
    match hu with
    | ⟨w, hw, hZw, hB⟩ =>
      simp only [Z, Bool.and_eq_true] at hZw
      exact ⟨w, hw, hZw.1, hB⟩
  have hX0B_split : setCard N (sumSet N X0 B) =
      setCard N (sumSet N Z B) + setCard N (fun u => sumSet N X0 B u && !sumSet N Z B u) := by
    have h1 := countBelow_split_mask (sumSet N X0 B) (sumSet N Z B) N
    have h2 : countBelow (fun u => sumSet N X0 B u && sumSet N Z B u) N = setCard N (sumSet N Z B) := by
      apply countBelow_congr N
      intro u hu
      cases hzb : sumSet N Z B u
      · simp
      · simp [hZB_sub u hu hzb]
    unfold setCard at h2 ⊢
    rw [h1, h2]
  -- Core Petridis margin inequality: `|X0+B \ Z+B| * |X0| <= |X0+B| * |X0 \ Z|`!
  have hmargin :
      setCard N (fun u => sumSet N X0 B u && !sumSet N Z B u) * setCard N X0 <=
      setCard N (sumSet N X0 B) * setCard N (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) := by
    by_cases hZ0 : setCard N Z = 0
    · have hX0_eq : setCard N (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) = setCard N X0 := by omega
      rw [hX0_eq]
      apply Nat.mul_le_mul_right (setCard N X0)
      omega
    · have hZ_pos : 0 < setCard N Z := Nat.pos_of_ne_zero hZ0
      have hZ_sub_A : ∀ x, x < N → Z x = true → A x = true := by
        intro x hx hZx
        simp only [Z, Bool.and_eq_true] at hZx
        exact hX0_sub x hx hZx.1
      have hminZ := hmin Z hZ_sub_A hZ_pos
      -- From `|X0+B|*|Z| <= |Z+B|*|X0|`, subtract both from `|X0+B|*|X0|`!
      have hl : setCard N (sumSet N Z B) * setCard N X0 +
                setCard N (fun u => sumSet N X0 B u && !sumSet N Z B u) * setCard N X0 =
                setCard N (sumSet N X0 B) * setCard N X0 := by
        rw [← Nat.add_mul, ← hX0B_split]
      have hr : setCard N (sumSet N X0 B) * setCard N Z +
                setCard N (sumSet N X0 B) * setCard N (fun x => X0 x && !sumSet N X0 C ((x + c) % N)) =
                setCard N (sumSet N X0 B) * setCard N X0 := by
        rw [← Nat.mul_add, ← hX0_split]
      omega
  -- Final addition: `hih + hmargin`!
  have h1 := Nat.mul_le_mul_right (setCard N X0) hX0BC'_le
  rw [Nat.add_mul] at h1
  change setCard N (sumSet N (sumSet N X0 B) C') * setCard N X0 <=
    setCard N (sumSet N X0 B) * setCard N (sumSet N X0 C')
  rw [hX0C'_eq, Nat.mul_add]
  omega

/-- **PETRIDIS CORE THEOREM (2012) ON `Z / N Z`**:
    For any Petridis minimizer `X0 ⊆ A` and ANY finite set `C : Nat → Bool`:
      `|X0 + B + C| * |X0| <= |X0 + B| * |X0 + C|`. -/
theorem petridis_core_aux (N : Nat) (A B X0 C : Nat → Bool) (hN : 0 < N)
    (hX0_sub : ∀ x, x < N → X0 x = true → A x = true)
    (hmin : ∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) → 0 < setCard N Y →
      setCard N (sumSet N X0 B) * setCard N Y <= setCard N (sumSet N Y B) * setCard N X0) :
    ∀ m, m <= N →
      let Cm := fun y => C y && decide (y < m)
      setCard N (sumSet N (sumSet N X0 B) Cm) * setCard N X0 <=
        setCard N (sumSet N X0 B) * setCard N (sumSet N X0 Cm)
  | 0, _ => by
    dsimp only
    have h0 : ∀ P : Nat → Bool, setCard N (sumSet N P (fun y => C y && decide (y < 0))) = 0 := by
      intro P
      unfold setCard
      have hz : ∀ z, z < N → sumSet N P (fun y => C y && decide (y < 0)) z = false := by
        intro z _
        cases h : sumSet N P (fun y => C y && decide (y < 0)) z
        · rfl
        · rw [sumSet_iff] at h
          match h with
          | ⟨_, _, _, hc⟩ => simp at hc
      rw [countBelow_congr N hz, countBelow_const_false]
    rw [h0 (sumSet N X0 B), h0 X0]
    simp
  | k + 1, hk => by
    have ih := petridis_core_aux N A B X0 C hN hX0_sub hmin k (Nat.le_of_lt hk)
    let Ck : Nat → Bool := fun y => C y && decide (y < k)
    let Ck1 : Nat → Bool := fun y => C y && decide (y < k + 1)
    by_cases hCk : C k = true
    · have heq_fn : ∀ y, Ck1 y = (Ck y || (y == k)) := by
        intro y
        simp only [Ck1, Ck]
        by_cases hy : y = k
        · subst hy
          simp [hCk]
        · by_cases hlt : y < k
          · have hlt1 : y < k + 1 := by omega
            have hne : (y == k) = false := by simp [hy]
            simp [hlt, hlt1, hne]
          · have hnot1 : ¬ (y < k + 1) := by omega
            have hne : (y == k) = false := by simp [hy]
            simp [hlt, hnot1, hne]
      have hfn : Ck1 = (fun y => Ck y || (y == k)) := funext heq_fn
      show setCard N (sumSet N (sumSet N X0 B) Ck1) * setCard N X0 <=
           setCard N (sumSet N X0 B) * setCard N (sumSet N X0 Ck1)
      rw [hfn]
      exact petridis_add_one N k A B X0 Ck hN hk hX0_sub hmin ih
    · have hCkf : C k = false := by cases h : C k <;> simp_all
      have hfn : Ck1 = Ck := by
        funext y
        simp only [Ck1, Ck]
        by_cases hy : y = k
        · subst hy
          simp [hCkf]
        · by_cases hlt : y < k
          · have hlt1 : y < k + 1 := by omega
            simp [hlt, hlt1]
          · have hnot1 : ¬ (y < k + 1) := by omega
            have hd1 : decide (y < k) = false := by simp [hlt]
            have hd2 : decide (y < k + 1) = false := by simp [hnot1]
            rw [hd1, hd2]
      show setCard N (sumSet N (sumSet N X0 B) Ck1) * setCard N X0 <=
           setCard N (sumSet N X0 B) * setCard N (sumSet N X0 Ck1)
      rw [hfn]
      exact ih

theorem petridis_core_inequality (N : Nat) (A B X0 C : Nat → Bool) (hN : 0 < N)
    (hX0_sub : ∀ x, x < N → X0 x = true → A x = true)
    (hmin : ∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) → 0 < setCard N Y →
      setCard N (sumSet N X0 B) * setCard N Y <= setCard N (sumSet N Y B) * setCard N X0) :
    setCard N (sumSet N (sumSet N X0 B) C) * setCard N X0 <=
      setCard N (sumSet N X0 B) * setCard N (sumSet N X0 C) := by
  have h := petridis_core_aux N A B X0 C hN hX0_sub hmin N (Nat.le_refl N)
  dsimp only at h
  have heq : ∀ P : Nat → Bool,
      setCard N (sumSet N P (fun y => C y && decide (y < N))) = setCard N (sumSet N P C) := by
    intro P
    apply countBelow_congr N
    intro z _
    cases h1 : sumSet N P (fun y => C y && decide (y < N)) z <;> cases h2 : sumSet N P C z
    · rfl
    · rw [sumSet_iff] at h2
      match h2 with
      | ⟨a, ha, hPa, hC⟩ =>
        have ht : sumSet N P (fun y => C y && decide (y < N)) z = true :=
          (sumSet_iff _ _ _ _).mpr ⟨a, ha, hPa, by simp [hC, subMod_lt N z a hN]⟩
        rw [ht] at h1
        contradiction
    · rw [sumSet_iff] at h1
      match h1 with
      | ⟨a, ha, hPa, hC⟩ =>
        simp [Bool.and_eq_true] at hC
        have ht : sumSet N P C z = true := (sumSet_iff _ _ _ _).mpr ⟨a, ha, hPa, hC.1⟩
        rw [ht] at h2
        contradiction
    · rfl
  rw [heq (sumSet N X0 B), heq X0] at h
  exact h

/-- Iterated sumset `k B = B + B + ... + B` on `Z / N Z` (`0 B = {0}`). -/
def iterSum (N : Nat) (B : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun x => x == 0
  | k + 1 => sumSet N B (iterSum N B k)

theorem sumSet_zero_eq (N : Nat) (X : Nat → Bool) (hN : 0 < N) :
    setCard N (sumSet N X (fun y => y == 0)) = setCard N X := by
  apply countBelow_congr N
  intro z hz
  cases h1 : sumSet N X (fun y => y == 0) z
  · cases hx : X z
    · rfl
    · have ht : sumSet N X (fun y => y == 0) z = true := by
        rw [sumSet_iff]
        refine ⟨z, hz, hx, ?_⟩
        have h0 : subMod N z z = 0 := by
          unfold subMod
          rw [Nat.mod_eq_of_lt hz]
          have hs : z + (N - z) = N := by omega
          rw [hs, Nat.mod_self]
        simp [h0]
      rw [ht] at h1
      contradiction
  · rw [sumSet_iff] at h1
    match h1 with
    | ⟨a, ha, hXa, h0⟩ =>
      simp at h0
      have haz : a = z := by
        have h := add_subMod_eq N z a hN hz
        rw [h0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h
        exact h
      rw [← haz]
      exact hXa.symm

theorem sumSet_assoc_card (N : Nat) (X B C : Nat → Bool) (hN : 0 < N) :
    setCard N (sumSet N (sumSet N X B) C) = setCard N (sumSet N X (sumSet N B C)) := by
  apply countBelow_congr N
  intro z hz
  cases h1 : sumSet N (sumSet N X B) C z <;> cases h2 : sumSet N X (sumSet N B C) z
  · rfl
  · rw [sumSet_iff] at h2
    match h2 with
    | ⟨x, hx, hXx, hBC⟩ =>
      rw [sumSet_iff] at hBC
      match hBC with
      | ⟨b, hb, hBb, hC⟩ =>
        let u := (x + b) % N
        have ht : sumSet N (sumSet N X B) C z = true := by
          rw [sumSet_iff]
          refine ⟨u, Nat.mod_lt _ hN, ?_, ?_⟩
          · rw [sumSet_iff]
            refine ⟨x, hx, hXx, ?_⟩
            rw [subMod_add_eq N x b hN hb]
            exact hBb
          · have hsub : subMod N z u = subMod N (subMod N z x) b := by
              unfold u subMod
              rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hb]
              have hcheck : ((x + b) % N + ((z + (N - x)) % N + (N - b)) % N) % N = z := by
                rw [← Nat.add_mod]
                have h2e : x + b + ((z + (N - x)) % N + (N - b)) =
                           (z + (N - x)) % N + x + (b + (N - b)) := by omega
                rw [h2e]
                have hbn : b + (N - b) = N := by omega
                rw [hbn, Nat.add_mod_right, Nat.add_mod ((z + (N - x)) % N), Nat.mod_mod, ← Nat.add_mod]
                have hxn : z + (N - x) + x = z + N := by omega
                rw [hxn, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
              have hr := subMod_add_eq N ((x + b) % N) (((z + (N - x)) % N + (N - b)) % N) hN (Nat.mod_lt _ hN)
              rw [hcheck] at hr
              exact hr
            rw [hsub]
            exact hC
        rw [ht] at h1
        contradiction
  · rw [sumSet_iff] at h1
    match h1 with
    | ⟨u, hu, hXB, hC⟩ =>
      rw [sumSet_iff] at hXB
      match hXB with
      | ⟨x, hx, hXx, hB⟩ =>
        let b := subMod N u x
        have hb : b < N := subMod_lt N u x hN
        have ht : sumSet N X (sumSet N B C) z = true := by
          rw [sumSet_iff]
          refine ⟨x, hx, hXx, ?_⟩
          rw [sumSet_iff]
          refine ⟨b, hb, hB, ?_⟩
          have hsub : subMod N (subMod N z x) b = subMod N z u := by
            have hux : (x + b) % N = u := add_subMod_eq N u x hN hu
            have huz : (u + subMod N z u) % N = z := add_subMod_eq N z u hN hz
            have htot : (b + subMod N z u) % N = subMod N z x := by
              have h1e : (x + (b + subMod N z u)) % N = z := by
                have hr : x + (b + subMod N z u) = (x + b) + subMod N z u := by omega
                rw [hr, Nat.add_mod, hux, Nat.mod_eq_of_lt (subMod_lt N z u hN), huz]
              have hr := subMod_add_eq N x ((b + subMod N z u) % N) hN (Nat.mod_lt _ hN)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1e] at hr
              exact hr.symm
            have hfin := subMod_add_eq N b (subMod N z u) hN (subMod_lt N z u hN)
            rw [htot] at hfin
            exact hfin
          rw [hsub]
          exact hC
        rw [ht] at h2
        contradiction
  · rfl

/-- **PLÜNNECKE ITERATED SUMSET GROWTH**:
    If `|X0 + B| <= K * |X0|` and `X0` is a Petridis minimizer, then for ALL `k : Nat`:
      `|X0 + k B| <= K ^ k * |X0|`. -/
theorem plunnecke_iterated_sumset (N K : Nat) (A B X0 : Nat → Bool)
    (hN : 0 < N) (hX0_pos : 0 < setCard N X0)
    (hX0_sub : ∀ x, x < N → X0 x = true → A x = true)
    (hmin : ∀ Y : Nat → Bool, (∀ x, x < N → Y x = true → A x = true) → 0 < setCard N Y →
      setCard N (sumSet N X0 B) * setCard N Y <= setCard N (sumSet N Y B) * setCard N X0)
    (hK : setCard N (sumSet N X0 B) <= K * setCard N X0) :
    ∀ k, setCard N (sumSet N X0 (iterSum N B k)) <= K ^ k * setCard N X0
  | 0 => by simp [iterSum, sumSet_zero_eq N X0 hN]
  | k + 1 => by
    have ih := plunnecke_iterated_sumset N K A B X0 hN hX0_pos hX0_sub hmin hK k
    simp only [iterSum]
    rw [← sumSet_assoc_card N X0 B (iterSum N B k) hN]
    have hpet := petridis_core_inequality N A B X0 (iterSum N B k) hN hX0_sub hmin
    have h1 : setCard N (sumSet N (sumSet N X0 B) (iterSum N B k)) * setCard N X0 <=
              (K * setCard N X0) * (K ^ k * setCard N X0) :=
      Nat.le_trans hpet (Nat.mul_le_mul hK ih)
    have h2 : (K * setCard N X0) * (K ^ k * setCard N X0) =
              (K ^ (k + 1) * setCard N X0) * setCard N X0 := by
      rw [Nat.pow_succ]
      grind
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 hX0_pos

/-! ### Part 4: Sumset Ruzsa Triangle Inequality & Full Plünnecke-Ruzsa `|mB - nB| <= K^{m+n} |A|` -/

theorem countBelow_add_split (p : Nat → Bool) (a : Nat) :
    ∀ b, countBelow p (a + b) = countBelow p a + countBelow (fun x => p (a + x)) b
  | 0 => by simp [countBelow]
  | b + 1 => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq]
    simp only [countBelow]
    rw [countBelow_add_split p a b, Nat.add_assoc]

theorem countBelow_prod_rows (A B : Nat → Bool) (N : Nat) (hN : 0 < N) :
    ∀ m, countBelow (fun idx => A (idx % N) && B (idx / N)) (m * N) =
         setCard N A * countBelow B m
  | 0 => by simp [countBelow]
  | m + 1 => by
    rw [Nat.succ_mul, countBelow_add_split, countBelow_prod_rows A B N hN m]
    have hrow : countBelow (fun x => A ((m * N + x) % N) && B ((m * N + x) / N)) N =
                if B m then setCard N A else 0 := by
      have hc : ∀ x, x < N → (A ((m * N + x) % N) && B ((m * N + x) / N)) = (if B m then A x else false) := by
        intro x hx
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
            Nat.add_mul_div_right x m hN, Nat.div_eq_of_lt hx, Nat.zero_add]
        cases B m <;> simp
      rw [countBelow_congr N hc]
      cases B m <;> simp [countBelow_const_false, setCard]
    rw [hrow]
    simp only [countBelow, Nat.mul_add]
    cases B m <;> simp

/-- Sumset-form Ruzsa Triangle Inequality: `|X| * |U - V| <= |X + U| * |X + V|`. -/
theorem ruzsa_sumset_triangle (N : Nat) (hN : 0 < N) (X U V : Nat → Bool) :
    setCard N X * setCard N (diffSet N U V) <=
      setCard N (sumSet N X U) * setCard N (sumSet N X V) := by
  change setCard N X * countBelow (diffSet N U V) N <=
    setCard N (sumSet N X U) * countBelow (sumSet N X V) N
  rw [← countBelow_prod_rows X (diffSet N U V) N hN N,
      ← countBelow_prod_rows (sumSet N X U) (sumSet N X V) N hN N]
  let v0Of : Nat → Nat := fun d => findWitness (fun y => V y && U ((y + d) % N)) N
  let u0Of : Nat → Nat := fun d => (v0Of d + d) % N
  -- Injection: `(x, d) ↦ ((x + u0Of d) % N, (x + v0Of d) % N)`!
  -- Recovery: `d = subMod N s1 s2`, `x = subMod N s2 (v0Of d)`!
  let φ : Nat → Nat := fun idx =>
    let x := idx % N
    let d := idx / N
    ((x + u0Of d) % N) + N * ((x + v0Of d) % N)
  apply countBelow_le_of_inj _ _ φ (N * N) (N * N)
  · intro idx hidx hmem
    simp only [Bool.and_eq_true] at hmem
    have hx_lt : idx % N < N := Nat.mod_lt idx hN
    have hw := findWitness_spec (fun y => V y && U ((y + idx / N) % N)) N hmem.2
    simp only [Bool.and_eq_true] at hw
    let s1 := (idx % N + u0Of (idx / N)) % N
    let s2 := (idx % N + v0Of (idx / N)) % N
    have hs1 : s1 < N := Nat.mod_lt _ hN
    have hs2 : s2 < N := Nat.mod_lt _ hN
    have hphi_lt : φ idx < N * N := by
      simp only [φ]
      have h1 : N * s2 + N <= N * N := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left N hs2
      dsimp only [s2] at h1
      omega
    have hmod : φ idx % N = s1 := by
      simp only [φ, s1]
      rw [Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs1]
    have hdiv : φ idx / N = s2 := by
      simp only [φ, s2]
      rw [Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hs1, Nat.zero_add]
    have h1_in : sumSet N X U s1 = true := by
      rw [sumSet_iff]
      refine ⟨idx % N, hx_lt, hmem.1, ?_⟩
      rw [subMod_add_eq N (idx % N) (u0Of (idx / N)) hN (Nat.mod_lt _ hN)]
      exact hw.2.2
    have h2_in : sumSet N X V s2 = true := by
      rw [sumSet_iff]
      refine ⟨idx % N, hx_lt, hmem.1, ?_⟩
      rw [subMod_add_eq N (idx % N) (v0Of (idx / N)) hN hw.1]
      exact hw.2.1
    refine ⟨hphi_lt, ?_⟩
    rw [hmod, hdiv]
    simp [h1_in, h2_in]
  · intro i1 i2 hi1 hi2 _ _ hphi_eq
    have hx1 : i1 % N < N := Nat.mod_lt i1 hN
    have hx2 : i2 % N < N := Nat.mod_lt i2 hN
    have hmod_eq : φ i1 % N = φ i2 % N := by rw [hphi_eq]
    have hdiv_eq : φ i1 / N = φ i2 / N := by rw [hphi_eq]
    have hs1_eq : (i1 % N + u0Of (i1 / N)) % N = (i2 % N + u0Of (i2 / N)) % N := by
      simp only [φ] at hmod_eq
      rw [Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hN),
          Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)] at hmod_eq
      exact hmod_eq
    have hs2_eq : (i1 % N + v0Of (i1 / N)) % N = (i2 % N + v0Of (i2 / N)) % N := by
      simp only [φ] at hdiv_eq
      rw [Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (Nat.mod_lt _ hN), Nat.zero_add,
          Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (Nat.mod_lt _ hN), Nat.zero_add] at hdiv_eq
      exact hdiv_eq
    -- Recover d = subMod N s1 s2!
    have hrec_d : ∀ i, i < N * N →
        subMod N ((i % N + u0Of (i / N)) % N) ((i % N + v0Of (i / N)) % N) = i / N := by
      intro i hi
      have hdi : i / N < N := Nat.div_lt_of_lt_mul hi
      have hadd : ((i % N + v0Of (i / N)) % N + i / N) % N = (i % N + u0Of (i / N)) % N := by
        unfold u0Of
        conv => lhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod (v0Of (i / N) + i / N), ← Nat.add_mod]
        rw [Nat.add_assoc]
      have hr := subMod_add_eq N ((i % N + v0Of (i / N)) % N) (i / N) hN hdi
      rw [hadd] at hr
      exact hr
    have hd_eq : i1 / N = i2 / N := by
      rw [← hrec_d i1 hi1, ← hrec_d i2 hi2, hs1_eq, hs2_eq]
    -- Recover x = subMod N s2 (v0Of d)!
    have hx_eq : i1 % N = i2 % N := by
      have r1 := subMod_add_eq N (v0Of (i1 / N)) (i1 % N) hN hx1
      have r2 := subMod_add_eq N (v0Of (i2 / N)) (i2 % N) hN hx2
      rw [Nat.add_comm] at r1 r2
      rw [← r1, ← r2, hs2_eq, hd_eq]
    have hdiv1 := Nat.div_add_mod i1 N
    have hdiv2 := Nat.div_add_mod i2 N
    rw [← hdiv1, ← hdiv2, hd_eq, hx_eq]

/-- **MAIN FULL PLÜNNECKE-RUZSA THEOREM ON `Z / N Z` (100% PURE LEAN 4 CORE)**:
    For ALL `N > 0`, ALL `A, B` with `0 < |A|` and `|A + B| <= K * |A|`, and ALL `m, n : Nat`:
      `|m B - n B| <= K ^ (m + n) * |A|`. -/
theorem plunnecke_ruzsa_mB_minus_nB (N K m n : Nat) (A B : Nat → Bool)
    (hN : 0 < N) (hA : 0 < setCard N A)
    (hK : setCard N (sumSet N A B) <= K * setCard N A) :
    setCard N (diffSet N (iterSum N B m) (iterSum N B n)) <= K ^ (m + n) * setCard N A := by
  match petridis_minimizer_exists N A B hA with
  | ⟨X0, hX0_sub, hX0_pos, hmin⟩ =>
    have hX0_le_A : setCard N X0 <= setCard N A := countBelow_mono N hX0_sub
    have hX0_K : setCard N (sumSet N X0 B) <= K * setCard N X0 := by
      have hmA := hmin A (fun _ _ h => h) hA
      have h1 := Nat.le_trans hmA (Nat.mul_le_mul_right (setCard N X0) hK)
      have h2 : (K * setCard N A) * setCard N X0 = (K * setCard N X0) * setCard N A := by grind
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_right h1 hA
    have hm := plunnecke_iterated_sumset N K A B X0 hN hX0_pos hX0_sub hmin hX0_K m
    have hn := plunnecke_iterated_sumset N K A B X0 hN hX0_pos hX0_sub hmin hX0_K n
    have htri := ruzsa_sumset_triangle N hN X0 (iterSum N B m) (iterSum N B n)
    have hcomb : setCard N X0 * setCard N (diffSet N (iterSum N B m) (iterSum N B n)) <=
                 (K ^ m * setCard N X0) * (K ^ n * setCard N X0) :=
      Nat.le_trans htri (Nat.mul_le_mul hm hn)
    have hrew : (K ^ m * setCard N X0) * (K ^ n * setCard N X0) =
                setCard N X0 * (K ^ (m + n) * setCard N X0) := by
      rw [Nat.pow_add]
      grind
    rw [hrew] at hcomb
    have hle_X0 := Nat.le_of_mul_le_mul_left hcomb hX0_pos
    exact Nat.le_trans hle_X0 (Nat.mul_le_mul_left (K ^ (m + n)) hX0_le_A)

/-- Non-vacuity witness for `plunnecke_ruzsa_mB_minus_nB` on `Z / 5 Z` with
    `A = B = {0, 1}`, `|A| = 2`, `|A + B| = 3 <= 2 * 2`, `K = 2`. -/
theorem nonvacuity_plunnecke_ruzsa :
    let N := 5
    let K := 2
    let A : Nat → Bool := fun x => (x == 0) || (x == 1)
    let B : Nat → Bool := fun x => (x == 0) || (x == 1)
    0 < N ∧ 0 < setCard N A ∧ setCard N (sumSet N A B) <= K * setCard N A ∧
      ∀ m n, setCard N (diffSet N (iterSum N B m) (iterSum N B n)) <= K ^ (m + n) * setCard N A := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro m n
  exact plunnecke_ruzsa_mB_minus_nB 5 2 m n
    (fun x => (x == 0) || (x == 1)) (fun x => (x == 0) || (x == 1))
    (by decide) (by decide) (by decide)

end Erdos142.PlunneckeRuzsa
