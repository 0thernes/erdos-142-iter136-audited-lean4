set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M005 — Ruzsa Triangle Inequality Core (`Erdos142.RuzsaCore`)

- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Original Source Module:** `RuzsaTriangleCore.lean` (Iteration 1–136 corpus, Module M005)
- **Audit Verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic Class:** `E_FormalizedKnown`
- **Standalone Lean 4.36.0 Verification:** Zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, standard axioms only.

## Honest Scope and Provenance

Erdős Problem #142 remains **open**. This module does **not** prove an asymptotic
formula for $r_k(N)$ or resolve Erdős #142. It provides a standalone, kernel-checked
formalization of classical finite additive combinatorics on the cyclic group $\mathbb{Z}/N\mathbb{Z}$
(for every $N > 0$ and arbitrary finite subsets $A, B, C \subseteq \{0, \dots, N-1\}$ represented
as Boolean predicates):

1. Finite counting by injection (`countBelow_le_of_inj`) and exact Cartesian product cardinality (`countBelow_prod_eq`).
2. Exact modular subtraction `subMod` and computable difference sets `diffSet` on $\mathbb{Z}/N\mathbb{Z}$, together with an explicit equivalence (`diffSet_iff_subMod`) matching the textbook definition $A - B = \{(a - b) \bmod N : a \in A,\, b \in B\}$.
3. **Ruzsa's triangle inequality** (`ruzsa_triangle_inequality`): $|A| \cdot |B - C| \le |A - B| \cdot |A - C|$.
4. **Difference-set symmetry** (`card_diffSet_symm`): $|A - B| = |B - A|$.
5. **Ruzsa self-difference corollary** (`ruzsa_self_diff_le`): $|B| \cdot |A - A| \le |B - A|^2$.

## Audit Findings

All 19 original theorem statements are mathematically sound and preserved verbatim without weakening.
The raw draft failed Lean 4.36.0 compilation solely due to tactic/rewrite script errors
(Lean 4.36 `simp` reduction of `==` in `countBelow_le_of_inj_aux`, rewrite direction in
`add_subMod_eq`, `subMod_add_eq`, `subMod_subMod_recover`, and `card_diffSet_le_symm`,
rewrite ordering and nonlinear `omega` step in `ruzsa_triangle_inequality`, and an unused `simp` argument in `findWitness_spec`).
All proofs have been repaired with zero warnings and verified under Lean 4.36.0.
-/

namespace Erdos142.RuzsaCore

/-! ### Part 1: Finite Counting & General Injection Theorem -/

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

/-- Erasing a single true point `z0 < M` decreases `countBelow q M` by exactly 1. -/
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
    · have hlt2 : z0 < M := by omega
      rw [countBelow_erase_eq q z0 M hlt2 hq]
      simp [heq]
      omega

/-- Inductive core of the finite counting injection lemma. -/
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
      have herase : countBelow q M = countBelow q' M + 1 :=
        countBelow_erase_eq q (φ k) M hk_img.1 hk_img.2
      rw [herase]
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

/-- **GENERAL FINITE COUNTING INJECTION THEOREM**:
    If `φ` maps `{x < M1 : p x = true}` injectively into `{z < M2 : q z = true}`,
    then `countBelow p M1 <= countBelow q M2`. -/
theorem countBelow_le_of_inj (p q : Nat → Bool) (φ : Nat → Nat) (M1 M2 : Nat)
    (hmem : ∀ x, x < M1 → p x = true → φ x < M2 ∧ q (φ x) = true)
    (hinj : ∀ x y, x < M1 → y < M1 → p x = true → p y = true → φ x = φ y → x = y) :
    countBelow p M1 <= countBelow q M2 :=
  countBelow_le_of_inj_aux p φ M2 M1 q hmem hinj

/-! ### Part 2: Exact Product Cardinality on `{0, ..., N - 1} × {0, ..., N - 1}` -/

theorem countBelow_add_split (p : Nat → Bool) (a : Nat) :
    ∀ b, countBelow p (a + b) = countBelow p a + countBelow (fun x => p (a + x)) b
  | 0 => by simp [countBelow]
  | b + 1 => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq]
    simp only [countBelow]
    rw [countBelow_add_split p a b, Nat.add_assoc]

theorem countBelow_const_false : ∀ k, countBelow (fun _ => false) k = 0
  | 0 => rfl
  | k + 1 => by simp [countBelow, countBelow_const_false k]

theorem countBelow_prod_rows (A B : Nat → Bool) (N : Nat) (hN : 0 < N) :
    ∀ m, countBelow (fun idx => A (idx % N) && B (idx / N)) (m * N) =
         setCard N A * countBelow B m
  | 0 => by simp [countBelow]
  | m + 1 => by
    have hmul : (m + 1) * N = m * N + N := Nat.succ_mul m N
    rw [hmul, countBelow_add_split, countBelow_prod_rows A B N hN m]
    have hrow : countBelow (fun x => A ((m * N + x) % N) && B ((m * N + x) / N)) N =
                if B m then setCard N A else 0 := by
      have hcongr : ∀ x, x < N →
          (A ((m * N + x) % N) && B ((m * N + x) / N)) = (if B m then A x else false) := by
        intro x hx
        have hmod : (m * N + x) % N = x := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
        have hdiv : (m * N + x) / N = m := by
          rw [Nat.add_comm, Nat.add_mul_div_right x m hN, Nat.div_eq_of_lt hx, Nat.zero_add]
        rw [hmod, hdiv]
        cases hbm : B m <;> simp
      rw [countBelow_congr N hcongr]
      cases hbm : B m
      · simp [countBelow_const_false]
      · simp [setCard]
    rw [hrow]
    simp only [countBelow, Nat.mul_add]
    cases hbm : B m <;> simp

theorem countBelow_prod_eq (A B : Nat → Bool) (N : Nat) (hN : 0 < N) :
    countBelow (fun idx => A (idx % N) && B (idx / N)) (N * N) =
      setCard N A * setCard N B :=
  countBelow_prod_rows A B N hN N

/-! ### Part 3: Modular Subtraction & Difference Sets on `Z / N Z` -/

/-- Exact modular difference `(x - y) mod N` over `Nat`. -/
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
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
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
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : y % N + d + (N - y % N) = d + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-- Key Ruzsa cancellation identity: `(a - c0) - (a - (c0 + d)) ≡ d (mod N)`. -/
theorem subMod_subMod_recover (N a c0 d : Nat) (hN : 0 < N) (hd : d < N) :
    subMod N (subMod N a c0) (subMod N a ((c0 + d) % N)) = d := by
  let u := subMod N a ((c0 + d) % N)
  let v := subMod N a c0
  have hv : v < N := subMod_lt N a _ hN
  have hba : ((c0 + d) % N + u) % N = a % N := by
    have h1 := add_subMod_eq N (a % N) ((c0 + d) % N) hN (Nat.mod_lt a hN)
    have hu_eq : subMod N (a % N) ((c0 + d) % N) = u := by
      unfold u subMod
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hu_eq] at h1
    exact h1
  have hca : (c0 + v) % N = a % N := by
    have h1 := add_subMod_eq N (a % N) c0 hN (Nat.mod_lt a hN)
    have hv_eq : subMod N (a % N) c0 = v := by
      unfold v subMod
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hv_eq] at h1
    exact h1
  -- Therefore (c0 + v) ≡ (c0 + d + u) (mod N), so v ≡ (u + d) (mod N).
  have heq_mod : (c0 + v) % N = (c0 + (u + d)) % N := by
    rw [hca, ← hba, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hre : c0 + d + u = c0 + (u + d) := by omega
    rw [hre]
  have hv_eq : v = (u + d) % N := by
    have hsub1 := subMod_add_eq N c0 v hN hv
    have hsub2 := subMod_add_eq N c0 ((u + d) % N) hN (Nat.mod_lt _ hN)
    have heq2 : (c0 + (u + d) % N) % N = (c0 + v) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← heq_mod]
    rw [heq2, hsub1] at hsub2
    exact hsub2
  show subMod N v u = d
  rw [hv_eq]
  exact subMod_add_eq N u d hN hd

/-- Boolean existential quantifier over `{0, ..., k - 1}`. -/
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

/-- Deterministic canonical witness selector for `existsBelow p k`. -/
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

/-- Exact difference set `A - B` on `Z / N Z`:
    `d ∈ A - B` iff `∃ y < N, B y = true ∧ A ((y + d) % N) = true`. -/
def diffSet (N : Nat) (A B : Nat → Bool) (d : Nat) : Bool :=
  existsBelow (fun y => B y && A ((y + d) % N)) N

theorem diffSet_iff (N : Nat) (A B : Nat → Bool) (d : Nat) :
    diffSet N A B d = true ↔ ∃ y, y < N ∧ B y = true ∧ A ((y + d) % N) = true := by
  unfold diffSet
  rw [existsBelow_eq_true]
  constructor
  · intro ⟨y, hy, h⟩
    simp [Bool.and_eq_true] at h
    exact ⟨y, hy, h.1, h.2⟩
  · intro ⟨y, hy, hb, ha⟩
    exact ⟨y, hy, by simp [hb, ha]⟩

/-- Fidelity check: for `d < N`, `diffSet N A B d = true` agrees with the textbook
    difference set `{(a - b) mod N : a ∈ A, b ∈ B}` on `Z / N Z`. -/
theorem diffSet_iff_subMod (N : Nat) (hN : 0 < N) (A B : Nat → Bool) (d : Nat) (hd : d < N) :
    diffSet N A B d = true ↔
      ∃ a, a < N ∧ ∃ b, b < N ∧ A a = true ∧ B b = true ∧ subMod N a b = d := by
  rw [diffSet_iff]
  constructor
  · intro ⟨y, hy, hb, ha⟩
    exact ⟨(y + d) % N, Nat.mod_lt _ hN, y, hy, ha, hb, subMod_add_eq N y d hN hd⟩
  · intro ⟨a, ha, b, hb, hA, hB, hsub⟩
    refine ⟨b, hb, hB, ?_⟩
    rw [← hsub, add_subMod_eq N a b hN ha]
    exact hA

/-! ### Part 4: Main Theorems — Ruzsa Triangle Inequality & Symmetry -/

/-- **EXACT RUZSA TRIANGLE INEQUALITY ON `Z / N Z`**:
    `∀ N > 0, ∀ A B C, |A| * |B - C| <= |A - B| * |A - C|`. -/
theorem ruzsa_triangle_inequality (N : Nat) (hN : 0 < N) (A B C : Nat → Bool) :
    setCard N A * setCard N (diffSet N B C) <=
      setCard N (diffSet N A B) * setCard N (diffSet N A C) := by
  rw [← countBelow_prod_eq A (diffSet N B C) N hN,
      ← countBelow_prod_eq (diffSet N A B) (diffSet N A C) N hN]
  -- Canonical witness `c0(d) ∈ C` with `(c0(d) + d) % N ∈ B`
  let c0Of : Nat → Nat := fun d => findWitness (fun y => C y && B ((y + d) % N)) N
  let b0Of : Nat → Nat := fun d => (c0Of d + d) % N
  -- Explicit Ruzsa injection on flat index `idx = a + N * d` (`a = idx % N`, `d = idx / N`):
  --   `(a, d) ↦ (u, v) = (subMod N a (b0Of d), subMod N a (c0Of d))` encoded as `u + N * v`
  let φ : Nat → Nat := fun idx =>
    let a := idx % N
    let d := idx / N
    subMod N a (b0Of d) + N * subMod N a (c0Of d)
  apply countBelow_le_of_inj _ _ φ (N * N) (N * N)
  · -- Membership: `φ idx < N * N` and `(u ∈ A - B) ∧ (v ∈ A - C)`
    intro idx _ hmem
    simp only [Bool.and_eq_true] at hmem
    have ha_lt : idx % N < N := Nat.mod_lt idx hN
    have hw := findWitness_spec (fun y => C y && B ((y + idx / N) % N)) N hmem.2
    simp only [Bool.and_eq_true] at hw
    have hu_lt : subMod N (idx % N) (b0Of (idx / N)) < N := subMod_lt N _ _ hN
    have hv_lt : subMod N (idx % N) (c0Of (idx / N)) < N := subMod_lt N _ _ hN
    have hphi_lt : φ idx < N * N := by
      simp only [φ]
      have h1 : N * subMod N (idx % N) (c0Of (idx / N)) + N <= N * N := by
        have hle : subMod N (idx % N) (c0Of (idx / N)) + 1 <= N := hv_lt
        have hm := Nat.mul_le_mul_left N hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        exact hm
      omega
    have hphi_mod : φ idx % N = subMod N (idx % N) (b0Of (idx / N)) := by
      simp only [φ]
      rw [Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    have hphi_div : φ idx / N = subMod N (idx % N) (c0Of (idx / N)) := by
      simp only [φ]
      rw [Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hu_lt, Nat.zero_add]
    have hu_in : diffSet N A B (subMod N (idx % N) (b0Of (idx / N))) = true := by
      rw [diffSet_iff]
      refine ⟨b0Of (idx / N), Nat.mod_lt _ hN, hw.2.2, ?_⟩
      rw [add_subMod_eq N (idx % N) (b0Of (idx / N)) hN ha_lt]
      exact hmem.1
    have hv_in : diffSet N A C (subMod N (idx % N) (c0Of (idx / N))) = true := by
      rw [diffSet_iff]
      refine ⟨c0Of (idx / N), hw.1, hw.2.1, ?_⟩
      rw [add_subMod_eq N (idx % N) (c0Of (idx / N)) hN ha_lt]
      exact hmem.1
    refine ⟨hphi_lt, ?_⟩
    rw [hphi_mod, hphi_div]
    simp [hu_in, hv_in]
  · -- Injectivity: recover `d = subMod N v u`, then recover `a = (b0Of d + u) % N`
    intro i1 i2 hi1 hi2 _ _ hphi_eq
    have ha1 : i1 % N < N := Nat.mod_lt i1 hN
    have ha2 : i2 % N < N := Nat.mod_lt i2 hN
    have hd1 : i1 / N < N := Nat.div_lt_of_lt_mul hi1
    have hd2 : i2 / N < N := Nat.div_lt_of_lt_mul hi2
    have hu1 : subMod N (i1 % N) (b0Of (i1 / N)) < N := subMod_lt N _ _ hN
    have hu2 : subMod N (i2 % N) (b0Of (i2 / N)) < N := subMod_lt N _ _ hN
    have hmod_eq : φ i1 % N = φ i2 % N := by rw [hphi_eq]
    have hdiv_eq : φ i1 / N = φ i2 / N := by rw [hphi_eq]
    have hu_eq : subMod N (i1 % N) (b0Of (i1 / N)) = subMod N (i2 % N) (b0Of (i2 / N)) := by
      simp only [φ] at hmod_eq
      rw [Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu1,
          Nat.mul_comm N, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu2] at hmod_eq
      exact hmod_eq
    have hv_eq : subMod N (i1 % N) (c0Of (i1 / N)) = subMod N (i2 % N) (c0Of (i2 / N)) := by
      simp only [φ] at hdiv_eq
      rw [Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hu1, Nat.zero_add,
          Nat.mul_comm N, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hu2, Nat.zero_add] at hdiv_eq
      exact hdiv_eq
    have hd_eq : i1 / N = i2 / N := by
      have r1 := subMod_subMod_recover N (i1 % N) (c0Of (i1 / N)) (i1 / N) hN hd1
      have r2 := subMod_subMod_recover N (i2 % N) (c0Of (i2 / N)) (i2 / N) hN hd2
      rw [← r1, ← r2]
      show subMod N (subMod N (i1 % N) (c0Of (i1 / N))) (subMod N (i1 % N) (b0Of (i1 / N))) =
           subMod N (subMod N (i2 % N) (c0Of (i2 / N))) (subMod N (i2 % N) (b0Of (i2 / N)))
      rw [hv_eq, hu_eq]
    have ha_eq : i1 % N = i2 % N := by
      have r1 := add_subMod_eq N (i1 % N) (b0Of (i1 / N)) hN ha1
      have r2 := add_subMod_eq N (i2 % N) (b0Of (i2 / N)) hN ha2
      rw [← r1, ← r2, hu_eq, hd_eq]
    rw [← Nat.div_add_mod i1 N, ← Nat.div_add_mod i2 N, hd_eq, ha_eq]

/-- Exact symmetry `|A - B| <= |B - A|` via negation bijection `d ↦ (N - d % N) % N`. -/
theorem card_diffSet_le_symm (N : Nat) (hN : 0 < N) (A B : Nat → Bool) :
    setCard N (diffSet N A B) <= setCard N (diffSet N B A) := by
  unfold setCard
  let negMod : Nat → Nat := fun d => subMod N 0 d
  apply countBelow_le_of_inj _ _ negMod N N
  · intro d hd hmem
    rw [diffSet_iff] at hmem
    match hmem with
    | ⟨y, hy, hb, ha⟩ =>
      refine ⟨subMod_lt N 0 d hN, ?_⟩
      rw [diffSet_iff]
      refine ⟨(y + d) % N, Nat.mod_lt _ hN, ha, ?_⟩
      have heq : ((y + d) % N + subMod N 0 d) % N = y := by
        unfold subMod
        rw [Nat.zero_add, Nat.mod_eq_of_lt hd]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : y + d + (N - d) = y + N := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [heq]
      exact hb
  · intro d1 d2 hd1 hd2 _ _ heq
    have h1 : negMod d1 = if d1 = 0 then 0 else N - d1 := by
      simp only [negMod, subMod, Nat.zero_add, Nat.mod_eq_of_lt hd1]
      by_cases hz : d1 = 0
      · subst hz
        simp
      · simp [hz, Nat.mod_eq_of_lt (by omega : N - d1 < N)]
    have h2 : negMod d2 = if d2 = 0 then 0 else N - d2 := by
      simp only [negMod, subMod, Nat.zero_add, Nat.mod_eq_of_lt hd2]
      by_cases hz : d2 = 0
      · subst hz
        simp
      · simp [hz, Nat.mod_eq_of_lt (by omega : N - d2 < N)]
    rw [h1, h2] at heq
    split at heq <;> split at heq <;> omega

/-- **EXACT DIFFERENCE-SET SYMMETRY**: `|A - B| = |B - A|`. -/
theorem card_diffSet_symm (N : Nat) (hN : 0 < N) (A B : Nat → Bool) :
    setCard N (diffSet N A B) = setCard N (diffSet N B A) :=
  Nat.le_antisymm (card_diffSet_le_symm N hN A B) (card_diffSet_le_symm N hN B A)

/-- **RUZSA SELF-DIFFERENCE COROLLARY**: `|B| * |A - A| <= |B - A|^2`. -/
theorem ruzsa_self_diff_le (N : Nat) (hN : 0 < N) (A B : Nat → Bool) :
    setCard N B * setCard N (diffSet N A A) <=
      setCard N (diffSet N B A) * setCard N (diffSet N B A) :=
  ruzsa_triangle_inequality N hN B A A

end Erdos142.RuzsaCore
