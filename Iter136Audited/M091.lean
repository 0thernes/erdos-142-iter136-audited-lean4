set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M091 — Exact Cyclic `r_3(Z/pZ)` (`p = 5, 7, 11`), Cyclic-Interval Embedding, and Sifting-vs-Behrend Calibration

- **Original atlas filename:** `M01_Z_Prime_3AP_Roth_CompleteCore.lean`
- **Namespace:** `Erdos142.M01ZPrime3APRothComplete`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)`, proves Roth's theorem (`r_3(N) = o(N)`), constructs
Behrend's lower bound, or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation for two purely proof-engineering reasons:
1. `simp only [ite_false, Nat.add_zero]` failed to reduce `Bool`-conditioned `if`
   expressions in `bitSet_encMask` under Lean 4.36.0.
2. Brute-force `∀ m : Fin 2048, ... := by decide` in `m01_exact_cyclic_r3_5_7_11`
   exhausted Lean 4.36.0's default `maxRecDepth`.

No mathematical defects were found in any of the 8 original theorem statements. All 8
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core. In `m01_exact_cyclic_r3_5_7_11`, the exact upper bounds
`r_3(Z/5Z) ≤ 2`, `r_3(Z/7Z) ≤ 3`, and `r_3(Z/11Z) ≤ 4` are proved directly via affine
invariance (`isCyclic3APFree_affine`, `cardInt_affine_eq`) reducing any set of size ≥ 2
to `0, 1 ∈ B` followed by elementary 3-AP conflict-clique partitioning (for `p = 11`:
`{2, 6, 10}` excluded, plus conflict triangles `{3, 5, 8}` and `{4, 7, 9}`), avoiding
exponential `Fin (2^p)` kernel enumeration completely.

**Exact formal boundary (what IS and is NOT proved):**
- **Proved:** Bitmask encoding (`encMask_lt`, `bitSet_encMask`); exact soundness and
  completeness of `hasCyclic3AP` (`hasCyclic3AP_false_of_free`,
  `hasCyclic3AP_false_iff_free`, `cyclic_ub_from_decide`); general affine invariance on
  `Z/pZ` (`isCyclic3APFree_affine`, `cardInt_affine_eq`); exact cyclic 3-AP-free extrema
  `r_3(Z/5Z) = 2` (`{0, 1}`), `r_3(Z/7Z) = 3` (`{0, 1, 3}`), and `r_3(Z/11Z) = 4`
  (`{0, 1, 3, 4}`); exact cyclic-to-interval embedding (`m01_cyclic_to_interval_embedding`)
  and sharpness of the `2 * M ≤ p + 1` threshold (`m01_cyclic_to_interval_sharp_4_and_5`);
  exact interval `r_3(5) = 4` (`m01_exact_interval_r3_5`); and the conditional algebraic
  sifting-vs-Behrend compatibility bound (`m01_sifting_vs_behrend_impossibility_barrier`)
  together with explicit nontrivial joint satisfiability of its hypotheses
  (`nonvacuity_m01_sifting_barrier`).
- **Not proved:** Roth's theorem (`r_3(N) = o(N)`), Kelley–Meka or Bloom–Sisask
  asymptotic upper bounds, Behrend's lower-bound construction, general-prime values of
  `r_3(Z/pZ)`, or any resolution of Erdős Problem #142.
-/

namespace Erdos142.M01ZPrime3APRothComplete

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
    rw [natFinSum_swap F m k,
        natFinSum_add (fun j => natFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem natFinSum_indicator (g : Nat → Nat) (x0 : Nat) :
    ∀ M, x0 < M → natFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [natFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : natFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc natFinSum (fun i => if i = M then g i else 0) M
            = natFinSum (fun _ => 0) M := natFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := natFinSum_zero M
      simp [hz]
    · simp [heq, natFinSum_indicator g x0 M (by omega)]

theorem natFinSum_bij (g φ ψ : Nat → Nat) (n : Nat)
    (hφ : ∀ i, i < n → φ i < n)
    (hψ : ∀ j, j < n → ψ j < n)
    (hψφ : ∀ i, i < n → ψ (φ i) = i)
    (hφψ : ∀ j, j < n → φ (ψ j) = j) :
    natFinSum (fun i => g (φ i)) n = natFinSum g n := by
  have hL : natFinSum (fun i => g (φ i)) n =
      natFinSum (fun i => natFinSum (fun j => if j = φ i then g j else 0) n) n :=
    natFinSum_congr n (fun i hi => (natFinSum_indicator g (φ i) n (hφ i hi)).symm)
  have hR : natFinSum (fun j => natFinSum (fun i => if i = ψ j then g j else 0) n) n =
      natFinSum g n :=
    natFinSum_congr n (fun j hj => natFinSum_indicator (fun _ => g j) (ψ j) n (hψ j hj))
  have hM : natFinSum (fun j => natFinSum (fun i => if j = φ i then g j else 0) n) n =
      natFinSum (fun j => natFinSum (fun i => if i = ψ j then g j else 0) n) n := by
    apply natFinSum_congr n
    intro j hj
    apply natFinSum_congr n
    intro i hi
    have hiff : j = φ i ↔ i = ψ j := by
      constructor
      · intro h
        rw [h, hψφ i hi]
      · intro h
        rw [h, hφψ j hj]
    by_cases h : j = φ i
    · have h' : i = ψ j := hiff.mp h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    · have h' : i ≠ ψ j := fun hc => h (hiff.mpr hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  rw [hL, natFinSum_swap, hM, hR]

def IsCyclic3APFree (p : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, x < p → 0 < d → d < p → A x = true → A ((x + d) % p) = true → A ((x + 2 * d) % p) = true → False

def IsInterval3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + 2 * d < N → A x = true → A (x + d) = true → A (x + 2 * d) = true → False

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

def bitSet (mask x : Nat) : Bool := (mask / 2 ^ x) % 2 == 1

def encMask (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 2 ^ x else 0) N

theorem encMask_lt (A : Nat → Bool) : ∀ N, encMask N A < 2 ^ N
  | 0 => by simp [encMask, natFinSum]
  | N + 1 => by
    unfold encMask
    simp only [natFinSum, Nat.pow_succ]
    have ih := encMask_lt A N
    unfold encMask at ih
    cases A N <;> simp <;> omega

theorem bitSet_encMask (A : Nat → Bool) : ∀ N x, x < N → bitSet (encMask N A) x = A x
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | N + 1, x, hx => by
    unfold encMask bitSet
    simp only [natFinSum]
    by_cases heq : x = N
    · subst heq
      have hlt := encMask_lt A x
      unfold encMask at hlt
      have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
      cases A x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
        rfl
      · simp only [↓reduceIte]
        have hd : (natFinSum (fun i => if A i then 2 ^ i else 0) x + 2 ^ x) / 2 ^ x = 1 := by
          have h1 := Nat.add_mul_div_left (natFinSum (fun i => if A i then 2 ^ i else 0) x) 1 hp
          simp only [Nat.mul_one] at h1
          rw [h1, Nat.div_eq_of_lt hlt]
        rw [hd]
        rfl
    · have hlt_N : x < N := by omega
      have hdiv : 2 ^ N = 2 ^ x * (2 * 2 ^ (N - x - 1)) := by
        have he : N = x + ((N - x - 1) + 1) := by omega
        conv => lhs; rw [he, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (N - x - 1)) 2]
      cases A N
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitSet_encMask A N x hlt_N
      · simp only [↓reduceIte]
        have hp : 0 < 2 ^ x := Nat.pow_pos (by omega)
        rw [hdiv, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
        exact bitSet_encMask A N x hlt_N

def hasCyclic3AP (p mask : Nat) : Bool :=
  (List.range p).any (fun x =>
    (List.range (p - 1)).any (fun r =>
      let d := r + 1
      bitSet mask x && bitSet mask ((x + d) % p) && bitSet mask ((x + 2 * d) % p)))

theorem hasCyclic3AP_false_of_free (p mask : Nat) (hfree : IsCyclic3APFree p (bitSet mask)) :
    hasCyclic3AP p mask = false := by
  cases h : hasCyclic3AP p mask
  · rfl
  · exfalso
    unfold hasCyclic3AP at h
    rw [List.any_eq_true] at h
    match h with
    | ⟨x, hx, h2⟩ =>
      rw [List.any_eq_true] at h2
      match h2 with
      | ⟨r, hr, h3⟩ =>
        have ⟨h4, h2d⟩ := (Bool.and_eq_true _ _).mp h3
        have ⟨h0d, h1d⟩ := (Bool.and_eq_true _ _).mp h4
        have hx' : x < p := List.mem_range.mp hx
        have hr' : r < p - 1 := List.mem_range.mp hr
        exact hfree x (r + 1) hx' (by omega) (by omega) h0d h1d h2d

theorem hasCyclic3AP_false_iff_free (p mask : Nat) :
    hasCyclic3AP p mask = false ↔ IsCyclic3APFree p (bitSet mask) := by
  constructor
  · intro hf x d hx hd_pos hd_lt h0 h1 h2
    have ht : hasCyclic3AP p mask = true := by
      unfold hasCyclic3AP
      rw [List.any_eq_true]
      refine ⟨x, List.mem_range.mpr hx, ?_⟩
      rw [List.any_eq_true]
      refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
      have hd_eq : d - 1 + 1 = d := by omega
      simp [hd_eq, h0, h1, h2]
    rw [hf] at ht
    cases ht
  · exact hasCyclic3AP_false_of_free p mask

theorem cyclic_ub_from_decide (p R : Nat)
    (hdec : ∀ m : Fin (2 ^ p), hasCyclic3AP p m.val = false → cardInt p (bitSet m.val) <= R) :
    ∀ A : Nat → Bool, IsCyclic3APFree p A → cardInt p A <= R := by
  intro A hA
  let m := encMask p A
  have hfm : IsCyclic3APFree p (bitSet m) := by
    intro x d hx hd_pos hd_lt h0 h1 h2
    have h0' : A x = true := by
      rw [← bitSet_encMask A p x hx]
      exact h0
    have h1' : A ((x + d) % p) = true := by
      rw [← bitSet_encMask A p _ (Nat.mod_lt _ (by omega))]
      exact h1
    have h2' : A ((x + 2 * d) % p) = true := by
      rw [← bitSet_encMask A p _ (Nat.mod_lt _ (by omega))]
      exact h2
    exact hA x d hx hd_pos hd_lt h0' h1' h2'
  have hc : cardInt p A = cardInt p (bitSet m) :=
    natFinSum_congr p (fun x hx => by rw [bitSet_encMask A p x hx])
  rw [hc]
  exact hdec ⟨m, encMask_lt A p⟩ (hasCyclic3AP_false_of_free p m hfm)

/-! ### General Affine Invariance on `Z/pZ` (for Zero-Enumeration Exact Upper Bounds) -/

theorem isCyclic3APFree_affine (p a s sInv : Nat) (A : Nat → Bool)
    (hp : 0 < p) (hinv : (s * sInv) % p = 1) (hfree : IsCyclic3APFree p A) :
    IsCyclic3APFree p (fun t => A ((a + s * t) % p)) := by
  intro t d _ hd_pos hd_lt h0 h1 h2
  let x := (a + s * t) % p
  let d' := (s * d) % p
  have hx_lt : x < p := Nat.mod_lt _ hp
  have hd'_lt : d' < p := Nat.mod_lt _ hp
  have hd'_pos : 0 < d' := by
    by_cases hz : d' = 0
    · exfalso
      dsimp [d'] at hz
      have h1' : (sInv * (s * d)) % p = 0 := by
        rw [Nat.mul_mod, hz]
        simp
      have h2' : (sInv * (s * d)) % p = d := by
        have hre : sInv * (s * d) = (s * sInv) * d := by
          rw [← Nat.mul_assoc, Nat.mul_comm sInv s]
        rw [hre, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hd_lt]
      omega
    · omega
  have hstep1 : (x + d') % p = (a + s * ((t + d) % p)) % p := by
    dsimp [x, d']
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.mul_add]
    rw [Nat.add_mod a (s * (t + d)), Nat.mul_mod s (t + d),
        Nat.add_mod a (s * ((t + d) % p)), Nat.mul_mod s ((t + d) % p), Nat.mod_mod]
  have hstep2 : (x + 2 * d') % p = (a + s * ((t + 2 * d) % p)) % p := by
    dsimp [x, d']
    have hmul : (2 * ((s * d) % p)) % p = (s * (2 * d)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm 2 s, Nat.mul_assoc]
    rw [Nat.add_mod, Nat.mod_mod, hmul, ← Nat.add_mod, Nat.add_assoc, ← Nat.mul_add]
    rw [Nat.add_mod a (s * (t + 2 * d)), Nat.mul_mod s (t + 2 * d),
        Nat.add_mod a (s * ((t + 2 * d) % p)), Nat.mul_mod s ((t + 2 * d) % p), Nat.mod_mod]
  dsimp only at h0 h1 h2
  rw [← hstep1] at h1
  rw [← hstep2] at h2
  exact hfree x d' hx_lt hd'_pos hd'_lt h0 h1 h2

theorem cardInt_affine_eq (p a s sInv : Nat) (A : Nat → Bool)
    (hp : 0 < p) (hinv : (s * sInv) % p = 1) :
    cardInt p (fun t => A ((a + s * t) % p)) = cardInt p A := by
  unfold cardInt
  let a' := a % p
  have ha'_lt : a' < p := Nat.mod_lt a hp
  let φ : Nat → Nat := fun t => (a + s * t) % p
  let ψ : Nat → Nat := fun y => (sInv * (y + (p - a'))) % p
  apply natFinSum_bij (fun y => if A y then 1 else 0) φ ψ p
  · intro i _
    exact Nat.mod_lt _ hp
  · intro j _
    exact Nat.mod_lt _ hp
  · intro i hi
    dsimp [φ, ψ]
    have hinner : ((a + s * i) % p + (p - a')) % p = (s * i) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ha_split : a = p * (a / p) + a' := (Nat.div_add_mod a p).symm
      have hp1 : p * (a / p + 1) = p * (a / p) + p := Nat.mul_succ p (a / p)
      have hre : a + s * i + (p - a') = s * i + p * (a / p + 1) := by omega
      rw [hre, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, hinner, ← Nat.mul_mod]
    have hre : sInv * (s * i) = (s * sInv) * i := by
      rw [← Nat.mul_assoc, Nat.mul_comm sInv s]
    rw [hre, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  · intro j hj
    dsimp [φ, ψ]
    have hmul : (s * ((sInv * (j + (p - a'))) % p)) % p = (j + (p - a')) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv,
          Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mod, hmul, ← Nat.add_mod]
    have ha_split : a = p * (a / p) + a' := (Nat.div_add_mod a p).symm
    have hp1 : p * (a / p + 1) = p * (a / p) + p := Nat.mul_succ p (a / p)
    have hre : a + (j + (p - a')) = j + p * (a / p + 1) := by omega
    rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem exists_one_of_one_le_cardInt (A : Nat → Bool) :
    ∀ n, 1 ≤ cardInt n A → ∃ a, a < n ∧ A a = true
  | 0, h => by
    simp [cardInt, natFinSum] at h
  | n + 1, h => by
    unfold cardInt at h
    simp only [natFinSum] at h
    cases hAn : A n
    · simp only [hAn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      match exists_one_of_one_le_cardInt A n h with
      | ⟨a, ha, hAa⟩ => exact ⟨a, Nat.lt_succ_of_lt ha, hAa⟩
    · exact ⟨n, Nat.lt_succ_self n, hAn⟩

theorem exists_two_of_two_le_cardInt (A : Nat → Bool) :
    ∀ n, 2 ≤ cardInt n A → ∃ a b, a < b ∧ b < n ∧ A a = true ∧ A b = true
  | 0, h => by
    simp [cardInt, natFinSum] at h
  | n + 1, h => by
    unfold cardInt at h
    simp only [natFinSum] at h
    cases hAn : A n
    · simp only [hAn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      match exists_two_of_two_le_cardInt A n h with
      | ⟨a, b, hab, hb, hAa, hAb⟩ => exact ⟨a, b, hab, Nat.lt_succ_of_lt hb, hAa, hAb⟩
    · simp only [hAn, ↓reduceIte] at h
      have h1 : 1 ≤ cardInt n A := by
        unfold cardInt
        omega
      match exists_one_of_one_le_cardInt A n h1 with
      | ⟨a, ha, hAa⟩ => exact ⟨a, n, ha, Nat.lt_succ_self n, hAa, hAn⟩

private theorem cyclic_ub_from_normalized (p R : Nat) (hp : 0 < p) (hR : 1 ≤ R)
    (hinv_all : ∀ s : Fin p, 0 < s.val → ∃ t : Fin p, (s.val * t.val) % p = 1)
    (hnorm : ∀ B : Nat → Bool, IsCyclic3APFree p B → B 0 = true → B 1 = true → cardInt p B ≤ R) :
    ∀ A : Nat → Bool, IsCyclic3APFree p A → cardInt p A ≤ R := by
  intro A hA
  by_cases h2 : 2 ≤ cardInt p A
  · match exists_two_of_two_le_cardInt A p h2 with
    | ⟨a, b, hab, hb, hAa, hAb⟩ =>
      let s := b - a
      have hs_pos : 0 < s := by omega
      have hs_lt : s < p := by omega
      match hinv_all ⟨s, hs_lt⟩ hs_pos with
      | ⟨sInv, hsInv⟩ =>
        let B : Nat → Bool := fun t => A ((a + s * t) % p)
        have hB_free : IsCyclic3APFree p B := isCyclic3APFree_affine p a s sInv.val A hp hsInv hA
        have hB0 : B 0 = true := by
          dsimp [B]
          rw [Nat.mod_eq_of_lt (by omega : a < p)]
          exact hAa
        have hB1 : B 1 = true := by
          dsimp [B]
          have hab_eq : a + s * 1 = b := by omega
          rw [hab_eq, Nat.mod_eq_of_lt hb]
          exact hAb
        have hcard : cardInt p B = cardInt p A := cardInt_affine_eq p a s sInv.val A hp hsInv
        rw [← hcard]
        exact hnorm B hB_free hB0 hB1
  · omega

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b
  · rfl
  · exact False.elim (h rfl)

private theorem r3_cyclic_5_ub : ∀ A : Nat → Bool, IsCyclic3APFree 5 A → cardInt 5 A <= 2 := by
  apply cyclic_ub_from_normalized 5 2 (by omega) (by omega) (by decide)
  intro B hfree h0 h1
  have h2 : B 2 = false := bool_eq_false_of_not_true (fun h => hfree 0 1 (by omega) (by omega) (by omega) h0 h1 h)
  have h3 : B 3 = false := bool_eq_false_of_not_true (fun h => hfree 1 2 (by omega) (by omega) (by omega) h1 h h0)
  have h4 : B 4 = false := bool_eq_false_of_not_true (fun h => hfree 4 1 (by omega) (by omega) (by omega) h h0 h1)
  simp [cardInt, natFinSum, h0, h1, h2, h3, h4]

private theorem r3_cyclic_7_ub : ∀ A : Nat → Bool, IsCyclic3APFree 7 A → cardInt 7 A <= 3 := by
  apply cyclic_ub_from_normalized 7 3 (by omega) (by omega) (by decide)
  intro B hfree h0 h1
  have h2 : B 2 = false := bool_eq_false_of_not_true (fun h => hfree 0 1 (by omega) (by omega) (by omega) h0 h1 h)
  have h4 : B 4 = false := bool_eq_false_of_not_true (fun h => hfree 1 3 (by omega) (by omega) (by omega) h1 h h0)
  have h6 : B 6 = false := bool_eq_false_of_not_true (fun h => hfree 6 1 (by omega) (by omega) (by omega) h h0 h1)
  have h35 : ¬ (B 3 = true ∧ B 5 = true) :=
    fun ⟨h3, h5⟩ => hfree 1 2 (by omega) (by omega) (by omega) h1 h3 h5
  have hpair : (if B 3 then 1 else 0) + (if B 5 then 1 else 0) ≤ 1 := by
    cases h3 : B 3 <;> cases h5 : B 5
    · decide
    · decide
    · decide
    · exact False.elim (h35 ⟨h3, h5⟩)
  simp only [cardInt, natFinSum, h0, h1, h2, h4, h6, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem r3_cyclic_11_ub : ∀ A : Nat → Bool, IsCyclic3APFree 11 A → cardInt 11 A <= 4 := by
  apply cyclic_ub_from_normalized 11 4 (by omega) (by omega) (by decide)
  intro B hfree h0 h1
  have h2 : B 2 = false := bool_eq_false_of_not_true (fun h => hfree 0 1 (by omega) (by omega) (by omega) h0 h1 h)
  have h6 : B 6 = false := bool_eq_false_of_not_true (fun h => hfree 1 5 (by omega) (by omega) (by omega) h1 h h0)
  have h10 : B 10 = false := bool_eq_false_of_not_true (fun h => hfree 10 1 (by omega) (by omega) (by omega) h h0 h1)
  have h35 : ¬ (B 3 = true ∧ B 5 = true) :=
    fun ⟨h3, h5⟩ => hfree 1 2 (by omega) (by omega) (by omega) h1 h3 h5
  have h38 : ¬ (B 3 = true ∧ B 8 = true) :=
    fun ⟨h3, h8⟩ => hfree 8 3 (by omega) (by omega) (by omega) h8 h0 h3
  have h58 : ¬ (B 5 = true ∧ B 8 = true) :=
    fun ⟨h5, h8⟩ => hfree 5 3 (by omega) (by omega) (by omega) h5 h8 h0
  have htri1 : (if B 3 then 1 else 0) + (if B 5 then 1 else 0) + (if B 8 then 1 else 0) ≤ 1 := by
    cases h3 : B 3 <;> cases h5 : B 5 <;> cases h8 : B 8
    · decide
    · decide
    · decide
    · exact False.elim (h58 ⟨h5, h8⟩)
    · decide
    · exact False.elim (h38 ⟨h3, h8⟩)
    · exact False.elim (h35 ⟨h3, h5⟩)
    · exact False.elim (h35 ⟨h3, h5⟩)
  have h47 : ¬ (B 4 = true ∧ B 7 = true) :=
    fun ⟨h4, h7⟩ => hfree 1 3 (by omega) (by omega) (by omega) h1 h4 h7
  have h49 : ¬ (B 4 = true ∧ B 9 = true) :=
    fun ⟨h4, h9⟩ => hfree 9 3 (by omega) (by omega) (by omega) h9 h1 h4
  have h79 : ¬ (B 7 = true ∧ B 9 = true) :=
    fun ⟨h7, h9⟩ => hfree 7 2 (by omega) (by omega) (by omega) h7 h9 h0
  have htri2 : (if B 4 then 1 else 0) + (if B 7 then 1 else 0) + (if B 9 then 1 else 0) ≤ 1 := by
    cases h4 : B 4 <;> cases h7 : B 7 <;> cases h9 : B 9
    · decide
    · decide
    · decide
    · exact False.elim (h79 ⟨h7, h9⟩)
    · decide
    · exact False.elim (h49 ⟨h4, h9⟩)
    · exact False.elim (h47 ⟨h4, h7⟩)
    · exact False.elim (h47 ⟨h4, h7⟩)
  simp only [cardInt, natFinSum, h0, h1, h2, h6, h10, Bool.false_eq_true, ↓reduceIte]
  omega

/-- **MAIN M01 THEOREM 1 (PURE-KERNEL EXACT CYCLIC `r_3(Z/5Z)=2`, `r_3(Z/7Z)=3`, `r_3(Z/11Z)=4`, Zero-native_decide!)**: -/
theorem m01_exact_cyclic_r3_5_7_11 :
    ((IsCyclic3APFree 5 (bitSet 3) ∧ cardInt 5 (bitSet 3) = 2) ∧ (∀ A, IsCyclic3APFree 5 A → cardInt 5 A <= 2)) ∧
    ((IsCyclic3APFree 7 (bitSet 11) ∧ cardInt 7 (bitSet 11) = 3) ∧ (∀ A, IsCyclic3APFree 7 A → cardInt 7 A <= 3)) ∧
    ((IsCyclic3APFree 11 (bitSet 27) ∧ cardInt 11 (bitSet 27) = 4) ∧ (∀ A, IsCyclic3APFree 11 A → cardInt 11 A <= 4)) := by
  have w5 : ∀ x d : Fin 5, 0 < d.val → bitSet 3 x.val = true → bitSet 3 ((x.val + d.val) % 5) = true → bitSet 3 ((x.val + 2 * d.val) % 5) = true → False := by decide
  have w7 : ∀ x d : Fin 7, 0 < d.val → bitSet 11 x.val = true → bitSet 11 ((x.val + d.val) % 7) = true → bitSet 11 ((x.val + 2 * d.val) % 7) = true → False := by decide
  have w11 : ∀ x d : Fin 11, 0 < d.val → bitSet 27 x.val = true → bitSet 27 ((x.val + d.val) % 11) = true → bitSet 27 ((x.val + 2 * d.val) % 11) = true → False := by decide
  refine ⟨⟨⟨fun x d hx hd hlt h0 h1 h2 => w5 ⟨x, hx⟩ ⟨d, hlt⟩ hd h0 h1 h2, by decide⟩, r3_cyclic_5_ub⟩,
          ⟨⟨fun x d hx hd hlt h0 h1 h2 => w7 ⟨x, hx⟩ ⟨d, hlt⟩ hd h0 h1 h2, by decide⟩, r3_cyclic_7_ub⟩,
          ⟨⟨fun x d hx hd hlt h0 h1 h2 => w11 ⟨x, hx⟩ ⟨d, hlt⟩ hd h0 h1 h2, by decide⟩, r3_cyclic_11_ub⟩⟩

/-- **MAIN M01 THEOREM 2 (EXACT CYCLIC-TO-INTERVAL EMBEDDING)**: -/
theorem m01_cyclic_to_interval_embedding (p : Nat) (A : Nat → Bool) :
    (IsCyclic3APFree p A → IsInterval3APFree p A) ∧
    (∀ M, 1 <= M → 2 * M <= p + 1 → IsInterval3APFree M A →
      IsCyclic3APFree p (fun x => decide (x < M) && A x)) := by
  constructor
  · intro hcyc x d hd hlt h0 h1 h2
    apply hcyc x d (by omega) hd (by omega) h0
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact h1
    · rw [Nat.mod_eq_of_lt hlt]
      exact h2
  · intro M hM hMp hint x d hx hd_pos hd_lt h0 h1 h2
    have ⟨hxM, hAx⟩ := (Bool.and_eq_true _ _).mp h0
    have hxM' : x < M := of_decide_eq_true hxM
    have ⟨hyM, hAy⟩ := (Bool.and_eq_true _ _).mp h1
    have hyM' : (x + d) % p < M := of_decide_eq_true hyM
    have ⟨hzM, hAz⟩ := (Bool.and_eq_true _ _).mp h2
    have hzM' : (x + 2 * d) % p < M := of_decide_eq_true hzM
    let y := (x + d) % p
    let z := (x + 2 * d) % p
    have hsum_mod : (x + z) % p = (2 * y) % p := by
      dsimp [y, z]
      rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      omega
    have hsum_eq : x + z = 2 * y := by
      rw [Nat.mod_eq_of_lt (by omega : x + z < p), Nat.mod_eq_of_lt (by omega : 2 * y < p)] at hsum_mod
      exact hsum_mod
    have hne : x ≠ y := by
      intro he
      dsimp [y] at he
      have h1' : (x + d) % p = x % p := by
        rw [he.symm, Nat.mod_eq_of_lt hx]
      have h2' : (x + d + (p - x)) % p = (x + (p - x)) % p := by
        rw [Nat.add_mod (x + d), h1', ← Nat.add_mod]
      have ea : x + d + (p - x) = d + p := by omega
      have eb : x + (p - x) = p := by omega
      rw [ea, eb, Nat.add_mod_right, Nat.mod_self, Nat.mod_eq_of_lt hd_lt] at h2'
      omega
    by_cases hxy : x < y
    · exact hint x (y - x) (by omega) (by omega) hAx
        (by rw [Nat.add_sub_of_le (by omega)]; exact hAy)
        (by rw [show x + 2 * (y - x) = z by omega]; exact hAz)
    · exact hint z (y - z) (by omega) (by omega) hAz
        (by rw [show z + (y - z) = y by omega]; exact hAy)
        (by rw [show z + 2 * (y - z) = x by omega]; exact hAx)

/-- Sharpness of the `2 * M ≤ p + 1` embedding bound:
    - At `p = 4, M = 3` (`2 * M = p + 2`), `{0, 2}` (`bitSet 5`) is interval 3-AP-free on `{0, 1, 2}`
      yet fails cyclic 3-AP-freeness in `Z/4Z` (`0, 2, (0 + 4) % 4 = 0`).
    - At odd prime `p = 5, M = 4` (smallest `M` violating `2 * M ≤ 6`), `{0, 1, 3}` (`bitSet 11`)
      is interval 3-AP-free on `{0, 1, 2, 3}` yet fails cyclic 3-AP-freeness in `Z/5Z` (`1, 3, 0`). -/
theorem m01_cyclic_to_interval_sharp_4_and_5 :
    (IsInterval3APFree 3 (bitSet 5) ∧
      ¬ IsCyclic3APFree 4 (fun x => decide (x < 3) && bitSet 5 x)) ∧
    (IsInterval3APFree 4 (bitSet 11) ∧
      ¬ IsCyclic3APFree 5 (fun x => decide (x < 4) && bitSet 11 x)) := by
  have hi3 : ∀ x d : Fin 3, 0 < d.val → x.val + 2 * d.val < 3 →
      bitSet 5 x.val = true → bitSet 5 (x.val + d.val) = true → bitSet 5 (x.val + 2 * d.val) = true → False := by decide
  have hi4 : ∀ x d : Fin 4, 0 < d.val → x.val + 2 * d.val < 4 →
      bitSet 11 x.val = true → bitSet 11 (x.val + d.val) = true → bitSet 11 (x.val + 2 * d.val) = true → False := by decide
  refine ⟨⟨fun x d hd hlt h0 h1 h2 => hi3 ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt h0 h1 h2, ?_⟩,
          ⟨fun x d hd hlt h0 h1 h2 => hi4 ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt h0 h1 h2, ?_⟩⟩
  · intro hcyc
    exact hcyc 0 2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  · intro hcyc
    exact hcyc 1 2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)

/-- Exact interval `r_3(5) = 4` (witness `bitSet 27 = {0, 1, 3, 4}`), contrasting with cyclic `r_3(Z/5Z) = 2`. -/
theorem m01_exact_interval_r3_5 :
    (IsInterval3APFree 5 (bitSet 27) ∧ cardInt 5 (bitSet 27) = 4) ∧
    (∀ A : Nat → Bool, IsInterval3APFree 5 A → cardInt 5 A ≤ 4) := by
  have hi5 : ∀ x d : Fin 5, 0 < d.val → x.val + 2 * d.val < 5 →
      bitSet 27 x.val = true → bitSet 27 (x.val + d.val) = true → bitSet 27 (x.val + 2 * d.val) = true → False := by decide
  refine ⟨⟨fun x d hd hlt h0 h1 h2 => hi5 ⟨x, by omega⟩ ⟨d, by omega⟩ hd hlt h0 h1 h2, by decide⟩, ?_⟩
  intro A hA
  have h012 : ¬ (A 0 = true ∧ A 1 = true ∧ A 2 = true) :=
    fun ⟨h0, h1, h2⟩ => hA 0 1 (by omega) (by omega) h0 h1 h2
  have hsub : (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + (if A 2 then 1 else 0) ≤ 2 := by
    cases h0 : A 0 <;> cases h1 : A 1 <;> cases h2 : A 2
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (h012 ⟨h0, h1, h2⟩)
  have h3 : (if A 3 then 1 else 0) ≤ 1 := by cases A 3 <;> decide
  have h4 : (if A 4 then 1 else 0) ≤ 1 := by cases A 4 <;> decide
  simp only [cardInt, natFinSum]
  omega

/-- **MAIN M01 THEOREM 3 (EXACT SIFTING-VS-BEHREND IMPOSSIBILITY CALIBRATION)**:
    If a multiplicative upper bound `(q + p)^T * |A| <= q^T * N` holds for EVERY 3-AP-free `A ⊆ {0..N-1}`,
    and there EXISTS a 3-AP-free `B ⊆ {0..N-1}` with `K_shell * |B| >= L_box`, then NECESSARILY:
      `(q + p)^T * L_box <= q^T * K_shell * N`! -/
theorem m01_sifting_vs_behrend_impossibility_barrier (N p q T K_shell L_box : Nat)
    (hub : ∀ A : Nat → Bool, IsInterval3APFree N A → (q + p) ^ T * cardInt N A <= q ^ T * N)
    (hlb : ∃ B : Nat → Bool, IsInterval3APFree N B ∧ L_box <= K_shell * cardInt N B) :
    (q + p) ^ T * L_box <= q ^ T * K_shell * N := by
  match hlb with
  | ⟨B, hB_free, hB_card⟩ =>
    have h1 := Nat.mul_le_mul_left ((q + p) ^ T) hB_card
    have h2 := Nat.mul_le_mul_left K_shell (hub B hB_free)
    have hr1 : (q + p) ^ T * (K_shell * cardInt N B) = K_shell * ((q + p) ^ T * cardInt N B) :=
      Nat.mul_left_comm ((q + p) ^ T) K_shell (cardInt N B)
    have hr2 : K_shell * (q ^ T * N) = q ^ T * K_shell * N := by
      rw [Nat.mul_left_comm K_shell (q ^ T) N, Nat.mul_assoc]
    rw [hr1] at h1
    rw [hr2] at h2
    exact Nat.le_trans h1 h2

/-- Explicit non-vacuity of `m01_sifting_vs_behrend_impossibility_barrier` with strictly
    positive nontrivial parameters `N = 5, p = 1, q = 9, T = 2, K_shell = 1, L_box = 4`
    (since `r_3(5) = 4`, `(9 + 1)^2 * 4 = 400 ≤ 405 = 9^2 * 5`, witnessed by `bitSet 27 = {0, 1, 3, 4}`). -/
theorem nonvacuity_m01_sifting_barrier :
    ∃ N p q T K_shell L_box : Nat,
      0 < N ∧ 0 < p ∧ 0 < q ∧ 0 < T ∧ 0 < K_shell ∧ 0 < L_box ∧
      (∀ A : Nat → Bool, IsInterval3APFree N A → (q + p) ^ T * cardInt N A <= q ^ T * N) ∧
      (∃ B : Nat → Bool, IsInterval3APFree N B ∧ L_box <= K_shell * cardInt N B) := by
  refine ⟨5, 1, 9, 2, 1, 4, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro A hA
    have hle := m01_exact_interval_r3_5.2 A hA
    omega
  · refine ⟨bitSet 27, m01_exact_interval_r3_5.1.1, ?_⟩
    rw [m01_exact_interval_r3_5.1.2]
    omega

end Erdos142.M01ZPrime3APRothComplete
