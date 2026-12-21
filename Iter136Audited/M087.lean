set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M087 — Prime-`p` Varnavides `k`-AP Supersaturation Transfer & Multi-Round Halting Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `M03_M04_Varnavides_Unified_EndToEnd.lean` (Module 87, namespace `Erdos142.M03M04VarnavidesUnified`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (Lean 4.36.0 tactic/rewrite incompatibilities: `natFinSum_swap` base-case rewrite, single-line `;` tactic chaining parsed inside `by omega`, `Nat.add_mod`/`Nat.mul_mod` pattern mismatches, `conv` over-rewriting `% p`, nonlinear `omega` goals on `(k - 1) * t` and `(k - 1) * (t0 + 1)`, `hsh` induction and `p` rewrite on both sides, unsimplified `if false = true`, and redundant `; grind` in `factor_mult_progress`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies all 16 original theorem statements of Module 87 verbatim, formally refutes
its impossible universal density-increment step-oracle premise in Part 3, and proves non-vacuous
corrected versions:

1. **Finite Sums & Prime-`p` Modular Shift/Scaling Bijections (Part 1 — Verified Verbatim):**
   Unconditionally proves all 11 original Part 1 theorems verbatim (`natFinSum_congr` through
   `natFinSum_mod_mul_eq`).
2. **Universal Prime-`p` Varnavides `k`-AP Supersaturation Transfer (Part 2 — Verified Verbatim):**
   Unconditionally proves `isCyclicKAP_iff` and `m03m04_prime_varnavides_supersaturation` verbatim
   without weakening: for every `p ≥ 2` with multiplicative inverses on `{1, ..., p - 1}`, every
   scale `1 ≤ M ≤ p`, every `k ≥ 3`, every `k`-AP-free bound `R` on `{0, ..., M - 1}`, and every
   `A ⊆ Z/pZ`,
   `(p - 1) * M * |A| ≤ (p - 1) * p * R + M^3 * T_k_nontriv p k A`.
   Also proves the direct supersaturation corollary `m03m04_prime_varnavides_pos_nontriv_kAP`
   (`p * R < M * |A| → 0 < T_k_nontriv p k A`) and certifies non-vacuity on `Z/5Z` at scale
   `M = 3, k = 3, R = 2` with `A = {0, 1, 2, 3}` (`nonvacuity_m03m04_prime_varnavides_Z5`).
3. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Step Oracle):**
   In the original extract, `m03m04_unified_end_to_end_halting` assumes a universal step oracle
   quantifying over **all** `st : FactorState` with `V_min ≤ st.den`, demanding a successor `st'`
   satisfying `st.den ≤ st'.den * K` and `(q + p) * st.num * st'.den ≤ q * st'.num * st.den`.
   Because `FactorState` admits full-density states at every volume threshold (e.g.,
   `⟨V_min + 1, V_min + 1, _, _⟩`), and more generally every state above the sharp ceiling
   `q * st.den < (q + p) * st.num`, NO valid successor `st'` with `st'.num ≤ st'.den` can exist
   whenever `0 < p`.
   * Formally characterized and refuted in `defect_above_ceiling_no_mult_step`,
     `defect_full_density_mult_forces_p_zero`, `defect_factorMultOracle_forces_p_zero`,
     `defect_factorMultOracle_iff_p_eq_zero` (`factorMultOracle ↔ p = 0` for `1 ≤ K`),
     `defect_factorMultOracle_refuted`, `defect_raw_stepOracle_refuted`,
     `defect_p_eq_zero_conclusion_trivial`, and the additive counterparts
     `defect_above_ceiling_no_add_step`, `defect_full_density_add_forces_p_zero`,
     `defect_factorAddOracle_iff_p_eq_zero`, `defect_factorAddOracle_refuted`, and
     `defect_no_universal_oracle`.
   * Consequently, while `factor_vol_survival`, `factor_mult_progress`, and the raw implication
     `m03m04_unified_end_to_end_halting` are preserved and proved verbatim, raw
     `m03m04_unified_end_to_end_halting` is **vacuously true for every positive increment `0 < p`**
     and degenerates at `p = 0` to the trivial consequence `q ^ T * init.num ≤ q ^ T * init.den` of
     `init.hle`.
4. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements for Part 3, each paired with
   explicit positive-increment (`p = 1 > 0`) non-vacuity and sharpness witnesses:
   * **Explicit finite-path bounds** (`factor_multiplicative_path_corrected`,
     `factor_additive_path_corrected`, `m03m04_finite_path_halting_corrected`,
     `m03m04_finite_path_volume_floor_corrected`, `m03m04_finite_path_additive_halting_corrected`):
     deduce exact volume survival, volume-floor preservation, and multiplicative/additive density
     halting along any concrete `T`-step path with zero universal oracle premise.
   * **Bounded-density universal step oracles & ceiling-hit dichotomy** (`factorBoundedMultOracle`,
     `factorBoundedAddOracle`, `m03m04_build_trajectory_bounded_mult_corrected`,
     `m03m04_unified_bounded_hits_ceiling_corrected`, `m03m04_build_trajectory_bounded_add_corrected`,
     `m03m04_unified_bounded_add_hits_ceiling_corrected`): guard the universal oracle by the exact
     achievable ceiling `(q + p) * st.num ≤ q * st.den` (resp. `q * st.num + p * st.den ≤ q * st.den`),
     universally satisfiable for every `1 ≤ K` and `0 < q`, and prove that dense initial states must
     exit above the density ceiling at some round `t < T` while preserving `V_min ≤ (seq t).den`.
   * **Invariant-guarded multi-round halting engine** (`m03m04_build_trajectory_invariant_corrected`,
     `m03m04_unified_halting_invariant_corrected`): restrict the step oracle to states satisfying an
     explicit invariant `P : FactorState → Prop`, proved jointly satisfiable for `p = 1 > 0`.

Part 2 formalizes an unconditional finite Varnavides averaging inequality over `Z/pZ`; Parts 3–5
formalize abstract natural-number volume-survival and density-increment halting recursion only.
Despite the informal commentary in the raw draft, Part 2 is not coupled to Part 3, and this module
does **not** formalize Green–Tao (`GT17`) inverse theorems, Gowers norms, nilsequences, Nil-Bohr
sets, any single-round `k`-AP density increment, or any asymptotic upper bound on `r_k(N)`.
-/

namespace Erdos142.M03M04VarnavidesUnified

/-! ### Part 1: Finite Sums & Prime-`p` Modular Shift/Scaling Bijections -/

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

theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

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

theorem natFinSum_split (f : Nat → Nat) (a : Nat) :
    ∀ b, natFinSum f (a + b) = natFinSum f a + natFinSum (fun i => f (a + i)) b
  | 0 => by simp [natFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [natFinSum]
    rw [natFinSum_split f a b]
    omega

theorem natFinSum_mod_add_eq (p : Nat) (hp : 0 < p) (f : Nat → Nat) (t : Nat) :
    natFinSum (fun x => f ((x + t) % p)) p = natFinSum f p := by
  let r := t % p
  have hr : r < p := Nat.mod_lt t hp
  have hrew : natFinSum (fun x => f ((x + t) % p)) p = natFinSum (fun x => f ((x + r) % p)) p := by
    apply natFinSum_congr p
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_mod x t p, Nat.add_mod x (t % p) p, Nat.mod_mod]
  rw [hrew]
  let a := p - r
  have hsplit : p = a + r := by omega
  have hsplit_lhs : natFinSum (fun x => f ((x + r) % p)) p =
      natFinSum (fun x => f ((x + r) % p)) a + natFinSum (fun i => f ((a + i + r) % p)) r := by
    conv => lhs; arg 2; rw [hsplit]
    exact natFinSum_split (fun x => f ((x + r) % p)) a r
  have h1 : natFinSum (fun x => f ((x + r) % p)) a = natFinSum (fun x => f (r + x)) a := by
    apply natFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < p), Nat.add_comm]
  have h2 : natFinSum (fun i => f ((a + i + r) % p)) r = natFinSum f r := by
    apply natFinSum_congr r
    intro i hi
    have he : a + i + r = i + p := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hsplit_rhs : natFinSum f p = natFinSum f r + natFinSum (fun x => f (r + x)) a := by
    conv => lhs; arg 2; rw [(by omega : p = r + a)]
    exact natFinSum_split f r a
  rw [hsplit_lhs, h1, h2, hsplit_rhs, Nat.add_comm]

theorem natFinSum_mod_mul_eq (p c : Nat) (hp : 0 < p) (hcop : ∃ inv, (c * inv) % p = 1) (f : Nat → Nat) :
    natFinSum (fun x => f ((c * x) % p)) p = natFinSum f p := by
  by_cases hp1 : p = 1
  · subst hp1
    simp [natFinSum]
  · match hcop with
    | ⟨inv, hinv⟩ =>
      have hbij : ∀ x y, x < p → y < p → ((c * x) % p = y ↔ x = (inv * y) % p) := by
        intro x y hx hy
        constructor
        · intro heq
          have h1 : (inv * (c * x)) % p = (inv * y) % p := by
            rw [Nat.mul_mod inv (c * x) p, heq, Nat.mul_mod inv y p, Nat.mod_eq_of_lt hy]
          have h2 : (inv * (c * x)) % p = x := by
            have ha : inv * (c * x) = (c * inv) * x := by grind
            rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
          rw [h2] at h1
          exact h1
        · intro heq
          subst heq
          rw [Nat.mul_mod c ((inv * y) % p) p, Nat.mod_mod, ← Nat.mul_mod]
          have ha : c * (inv * y) = (c * inv) * y := by grind
          rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]
      have h1 : natFinSum (fun x => f ((c * x) % p)) p =
                natFinSum (fun x => natFinSum (fun y => if y = (c * x) % p then f y else 0) p) p := by
        apply natFinSum_congr p
        intro x _
        exact (natFinSum_indicator f ((c * x) % p) p (Nat.mod_lt _ hp)).symm
      rw [h1, natFinSum_swap]
      apply natFinSum_congr p
      intro y hy
      have h2 : ∀ x, x < p →
          (if y = (c * x) % p then f y else 0) = if x = (inv * y) % p then f y else 0 := by
        intro x hx
        split <;> split
        · rfl
        · rename_i hEq1 hNe2
          exact absurd ((hbij x y hx hy).mp hEq1.symm) hNe2
        · rename_i hNe1 hEq2
          exact absurd ((hbij x y hx hy).mpr hEq2).symm hNe1
        · rfl
      rw [natFinSum_congr p h2,
          natFinSum_indicator (fun _ => f y) ((inv * y) % p) p (Nat.mod_lt _ hp)]

/-! ### Part 2: Universal Prime-`p` Varnavides `k`-AP Supersaturation Transfer Theorem (`M03/M04`) -/

def IsKAPFreeInt (M k : Nat) (B : Nat → Bool) : Prop :=
  ∀ i t, 0 < t → i + (k - 1) * t < M → (∀ r, r < k → B (i + r * t) = true) → False

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

def isCyclicKAP (p k : Nat) (A : Nat → Bool) (x d : Nat) : Bool :=
  (List.range k).all (fun r => A ((x + r * d) % p))

theorem isCyclicKAP_iff (p k : Nat) (A : Nat → Bool) (x d : Nat) :
    isCyclicKAP p k A x d = true ↔ ∀ r, r < k → A ((x + r * d) % p) = true := by
  unfold isCyclicKAP
  simp [List.all_eq_true, List.mem_range]

def T_k_nontriv (p k : Nat) (A : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun r => if isCyclicKAP p k A x (r + 1) then 1 else 0) (p - 1)) p

/-- **MAIN M03/M04 THEOREM 1 (UNIVERSAL PRIME-`p` VARNAVIDES `k`-AP SUPERSATURATION TRANSFER — VERIFIED VERBATIM):**
    For EVERY prime `p >= 2` (more generally any `p >= 2` whose nonzero residues are invertible),
    EVERY scale `1 <= M <= p`, EVERY `k >= 3`, and EVERY `A ⊆ Z/pZ`:
    if EVERY `k`-AP-free subset of `{0 .. M - 1}` has size `<= R`, then:
      `(p - 1) * M * |A| <= (p - 1) * p * R + M^3 * T_k^{nontriv}(A)`. -/
theorem m03m04_prime_varnavides_supersaturation (p M k R : Nat) (hp : 2 <= p) (hM1 : 1 <= M) (hMp : M <= p) (hk : 3 <= k)
    (hprime : ∀ r, 0 < r → r < p → ∃ inv, (r * inv) % p = 1)
    (hRk : ∀ B : Nat → Bool, IsKAPFreeInt M k B → cardInt M B <= R)
    (A : Nat → Bool) :
    (p - 1) * M * cardInt p A <= (p - 1) * p * R + M * M * M * T_k_nontriv p k A := by
  let subCard : Nat → Nat → Nat := fun u a => natFinSum (fun i => if A ((a + i * (u + 1)) % p) then 1 else 0) M
  let subAPs : Nat → Nat → Nat := fun u a =>
    natFinSum (fun i => natFinSum (fun t0 =>
      if decide (i + (k - 1) * (t0 + 1) < M) && isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p) then 1 else 0) M) M
  -- Step 1: Total incidence `∑_{u < p-1} ∑_{a < p} |B_{a, u+1}| = (p - 1) * M * |A|`.
  have hinc_eq : natFinSum (fun u => natFinSum (fun a => subCard u a) p) (p - 1) = (p - 1) * M * cardInt p A := by
    have hu : ∀ u, u < p - 1 → natFinSum (fun a => subCard u a) p = M * cardInt p A := by
      intro u _
      unfold subCard
      rw [natFinSum_swap]
      have hi : ∀ i, i < M → natFinSum (fun a => if A ((a + i * (u + 1)) % p) then 1 else 0) p = cardInt p A := fun i _ =>
        natFinSum_mod_add_eq p (by omega) (fun x => if A x then 1 else 0) (i * (u + 1))
      rw [natFinSum_congr M hi, natFinSum_const]
    rw [natFinSum_congr (p - 1) hu, natFinSum_const, Nat.mul_assoc]
  -- Step 2: Pointwise on EVERY `(u, a)`: `subCard u a <= R + M * subAPs u a`.
  have hpt : ∀ u a, u < p - 1 → a < p → subCard u a <= R + M * subAPs u a := by
    intro u a _ _
    by_cases h0 : subAPs u a = 0
    · rw [h0, Nat.mul_zero, Nat.add_zero]
      apply hRk (fun i => A ((a + i * (u + 1)) % p))
      intro i t ht_pos hlt hall
      have h2t : 2 * t <= (k - 1) * t := Nat.mul_le_mul_right t (by omega)
      have ht_ltM : t - 1 < M := by omega
      have hi_ltM : i < M := by omega
      have hterm_le : ∀ (f : Nat → Nat) n j, j < n → f j <= natFinSum f n := by
        intro f n
        induction n with
        | zero =>
          intro _ hj
          omega
        | succ q ih =>
          intro j hj
          simp only [natFinSum]
          by_cases he : j = q
          · subst he
            omega
          · have hih := ih j (by omega)
            omega
      have h1 := hterm_le
        (fun i0 => natFinSum (fun t0 =>
          if decide (i0 + (k - 1) * (t0 + 1) < M) &&
              isCyclicKAP p k A ((a + i0 * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p)
          then 1 else 0) M) M i hi_ltM
      have h2 := hterm_le
        (fun t0 => if decide (i + (k - 1) * (t0 + 1) < M) &&
            isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p)
          then 1 else 0) M (t - 1) ht_ltM
      have hle : (if decide (i + (k - 1) * (t - 1 + 1) < M) &&
            isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t - 1 + 1) * (u + 1)) % p)
          then 1 else 0) <= subAPs u a :=
        Nat.le_trans h2 h1
      have hteq : t - 1 + 1 = t := by omega
      have hcyc : isCyclicKAP p k A ((a + i * (u + 1)) % p) ((t * (u + 1)) % p) = true := by
        rw [isCyclicKAP_iff]
        intro r hr
        have hmod : ((a + i * (u + 1)) % p + r * ((t * (u + 1)) % p)) % p =
            (a + (i + r * t) * (u + 1)) % p := by
          rw [Nat.add_mod ((a + i * (u + 1)) % p), Nat.mod_mod,
              Nat.mul_mod r ((t * (u + 1)) % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1
          grind
        rw [hmod]
        exact hall r hr
      rw [hteq, h0] at hle
      simp [hlt, hcyc] at hle
    · have hsc_le : subCard u a <= M := by
        unfold subCard
        have hmono := natFinSum_mono M (fun i _ => by
          cases A ((a + i * (u + 1)) % p) <;> simp
          : ∀ i, i < M → (if A ((a + i * (u + 1)) % p) then 1 else 0) <= 1)
        rw [natFinSum_const, Nat.mul_one] at hmono
        exact hmono
      have hge1 : 1 <= subAPs u a := by omega
      have hMle := Nat.mul_le_mul_left M hge1
      simp only [Nat.mul_one] at hMle
      omega
  -- Step 3: Double-counting `∑_{u < p-1} ∑_{a < p} subAPs u a <= M^2 * T_k_nontriv p k A`.
  have hsum_aps : natFinSum (fun u => natFinSum (fun a => subAPs u a) p) (p - 1) <= M * M * T_k_nontriv p k A := by
    unfold subAPs
    rw [natFinSum_congr (p - 1) (fun u _ => natFinSum_swap _ p M), natFinSum_swap]
    rw [natFinSum_congr M (fun i _ => by
      rw [natFinSum_congr (p - 1) (fun u _ => natFinSum_swap _ p M), natFinSum_swap])]
    have hi_le : ∀ i, i < M →
        natFinSum (fun t0 => natFinSum (fun u => natFinSum (fun a =>
          if decide (i + (k - 1) * (t0 + 1) < M) &&
              isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p)
          then 1 else 0) p) (p - 1)) M <=
        M * T_k_nontriv p k A := by
      intro i _
      have ht_le : ∀ t0, t0 < M →
          natFinSum (fun u => natFinSum (fun a =>
            if decide (i + (k - 1) * (t0 + 1) < M) &&
                isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p)
            then 1 else 0) p) (p - 1) <=
          T_k_nontriv p k A := by
        intro t0 _
        by_cases hfit : i + (k - 1) * (t0 + 1) < M
        · simp only [hfit, decide_true, Bool.true_and]
          have h1 : ∀ u, u < p - 1 →
              natFinSum (fun a => if isCyclicKAP p k A ((a + i * (u + 1)) % p) (((t0 + 1) * (u + 1)) % p) then 1 else 0) p =
              natFinSum (fun x => if isCyclicKAP p k A x (((t0 + 1) * (u + 1)) % p) then 1 else 0) p := fun u _ =>
            natFinSum_mod_add_eq p (by omega)
              (fun x => if isCyclicKAP p k A x (((t0 + 1) * (u + 1)) % p) then 1 else 0) (i * (u + 1))
          rw [natFinSum_congr (p - 1) h1, natFinSum_swap]
          unfold T_k_nontriv
          apply natFinSum_mono p
          intro x _
          have h2t : 2 * (t0 + 1) <= (k - 1) * (t0 + 1) := Nat.mul_le_mul_right (t0 + 1) (by omega)
          have ht_lt_p : t0 + 1 < p := by omega
          have hcop := hprime (t0 + 1) (by omega) ht_lt_p
          let g : Nat → Nat := fun s => if s = 0 then 0 else if isCyclicKAP p k A x s then 1 else 0
          have hshift_g : ∀ (h : Nat → Nat), h 0 = 0 → natFinSum h p = natFinSum (fun r => h (r + 1)) (p - 1) := by
            intro h h0
            have hsh : ∀ n, natFinSum h (n + 1) = h 0 + natFinSum (fun r => h (r + 1)) n := by
              intro n
              induction n with
              | zero => simp [natFinSum]
              | succ q ih =>
                change natFinSum h (q + 1) + h (q + 1) =
                  h 0 + (natFinSum (fun r => h (r + 1)) q + h (q + 1))
                rw [ih]
                omega
            conv => lhs; arg 2; rw [show p = (p - 1) + 1 by omega]
            rw [hsh (p - 1), h0, Nat.zero_add]
          have hmul_g := natFinSum_mod_mul_eq p (t0 + 1) (by omega) hcop g
          have hg0 : g 0 = 0 := rfl
          have hgm0 : g (((t0 + 1) * 0) % p) = 0 := by simp [g]
          rw [hshift_g g hg0, hshift_g (fun s => g (((t0 + 1) * s) % p)) hgm0] at hmul_g
          have hL_eq : natFinSum (fun r => if isCyclicKAP p k A x (((t0 + 1) * (r + 1)) % p) then 1 else 0) (p - 1) =
                       natFinSum (fun r => g (((t0 + 1) * (r + 1)) % p)) (p - 1) := by
            apply natFinSum_congr (p - 1)
            intro r hr
            unfold g
            have hnz : ((t0 + 1) * (r + 1)) % p ≠ 0 := by
              intro hz
              match hcop with
              | ⟨inv, hinv⟩ =>
                have h1' : (inv * ((t0 + 1) * (r + 1))) % p = 0 := by
                  rw [Nat.mul_mod inv, hz, Nat.mul_zero, Nat.zero_mod]
                have h2' : (inv * ((t0 + 1) * (r + 1))) % p = r + 1 := by
                  have ha : inv * ((t0 + 1) * (r + 1)) = ((t0 + 1) * inv) * (r + 1) := by grind
                  rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : r + 1 < p)]
                omega
            simp [hnz]
          have hR_eq : natFinSum (fun r => g (r + 1)) (p - 1) =
                       natFinSum (fun r => if isCyclicKAP p k A x (r + 1) then 1 else 0) (p - 1) := by
            apply natFinSum_congr (p - 1)
            intro r _
            unfold g
            simp
          rw [hL_eq, hmul_g, hR_eq]
          exact Nat.le_refl _
        · simp only [hfit, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [natFinSum_congr (p - 1) (fun _ _ => natFinSum_zero p), natFinSum_zero]
          exact Nat.zero_le _
      have hs := natFinSum_mono M ht_le
      rw [natFinSum_const] at hs
      exact hs
    have hs2 := natFinSum_mono M hi_le
    rw [natFinSum_const, ← Nat.mul_assoc] at hs2
    exact hs2
  -- Combine Step 1, Step 2, Step 3.
  have hcomb := natFinSum_mono (p - 1) (fun u hu => natFinSum_mono p (fun a ha => hpt u a hu ha))
  rw [hinc_eq] at hcomb
  have hR_exp : natFinSum (fun u => natFinSum (fun a => R + M * subAPs u a) p) (p - 1) =
                (p - 1) * p * R + M * natFinSum (fun u => natFinSum (fun a => subAPs u a) p) (p - 1) := by
    have hu : ∀ u, u < p - 1 →
        natFinSum (fun a => R + M * subAPs u a) p = p * R + M * natFinSum (fun a => subAPs u a) p := fun u _ => by
      rw [natFinSum_add, natFinSum_const, natFinSum_mul_left]
    rw [natFinSum_congr (p - 1) hu, natFinSum_add, natFinSum_const, natFinSum_mul_left, Nat.mul_assoc]
  rw [hR_exp] at hcomb
  have hm := Nat.mul_le_mul_left M hsum_aps
  have hM3 : M * (M * M * T_k_nontriv p k A) = M * M * M * T_k_nontriv p k A := by grind
  rw [hM3] at hm
  omega

/-- Direct positive-count supersaturation corollary of `m03m04_prime_varnavides_supersaturation`:
    whenever the density of `A ⊆ Z/pZ` strictly exceeds the `k`-AP-free threshold `R / M` on
    `{0, ..., M - 1}` (i.e., `p * R < M * cardInt p A`), `A` must contain at least one nontrivial
    cyclic `k`-AP (`0 < T_k_nontriv p k A`). -/
theorem m03m04_prime_varnavides_pos_nontriv_kAP (p M k R : Nat) (hp : 2 <= p) (hM1 : 1 <= M)
    (hMp : M <= p) (hk : 3 <= k)
    (hprime : ∀ r, 0 < r → r < p → ∃ inv, (r * inv) % p = 1)
    (hRk : ∀ B : Nat → Bool, IsKAPFreeInt M k B → cardInt M B <= R)
    (A : Nat → Bool) (hdense : p * R < M * cardInt p A) :
    0 < T_k_nontriv p k A := by
  have hsup := m03m04_prime_varnavides_supersaturation p M k R hp hM1 hMp hk hprime hRk A
  by_cases hT : T_k_nontriv p k A = 0
  · exfalso
    rw [hT, Nat.mul_zero, Nat.add_zero] at hsup
    have hL : (p - 1) * M * cardInt p A = (p - 1) * (M * cardInt p A) := Nat.mul_assoc _ _ _
    have hR : (p - 1) * p * R = (p - 1) * (p * R) := Nat.mul_assoc _ _ _
    rw [hL, hR] at hsup
    have hle := Nat.le_of_mul_le_mul_left hsup (by omega : 0 < p - 1)
    omega
  · omega

/-! ### Part 3: Original Multi-Round Halting (Preserved Verbatim) & Formal Defect Refutation -/

structure FactorState where
  num  : Nat
  den  : Nat
  hpos : 0 < den
  hle  : num <= den

theorem factor_vol_survival (vol : Nat → Nat) (K : Nat) :
    ∀ t, (∀ s, s < t → vol s <= vol (s + 1) * K) → vol 0 <= vol t * K ^ t
  | 0, _ => by simp
  | t + 1, hstep => by
    have ih := factor_vol_survival vol K t (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have h1 := Nat.mul_le_mul_right (K ^ t) hst
    have hp : vol (t + 1) * K * K ^ t = vol (t + 1) * K ^ (t + 1) := by
      rw [Nat.pow_succ]
      grind
    rw [hp] at h1
    exact Nat.le_trans ih h1

theorem factor_mult_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := factor_mult_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_left (q + p) (Nat.mul_le_mul_right (den (t + 1)) ih)
    have h2 := Nat.mul_le_mul_left (q ^ t) (Nat.mul_le_mul_right (den 0) hst)
    have hL : (q + p) * ((q + p) ^ t * num 0 * den t * den (t + 1)) =
              ((q + p) ^ (t + 1) * num 0 * den (t + 1)) * den t := by
      rw [Nat.pow_succ]
      grind
    have hM : (q + p) * (q ^ t * num t * den 0 * den (t + 1)) =
              q ^ t * ((q + p) * num t * den (t + 1) * den 0) := by
      grind
    have hR : q ^ t * (q * num (t + 1) * den t * den 0) =
              (q ^ (t + 1) * num (t + 1) * den 0) * den t := by
      rw [Nat.pow_succ]
      grind
    rw [hL, hM] at h1
    rw [hR] at h2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hdt

/-- Single-round multiplicative volume survival inequality `st.den ≤ st'.den * K`. -/
def factorVolStep (K : Nat) (st st' : FactorState) : Prop :=
  st.den ≤ st'.den * K

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def factorMultStep (p q : Nat) (st st' : FactorState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def factorAddStep (p q : Nat) (st st' : FactorState) : Prop :=
  q * st.num * st'.den + p * st.den * st'.den ≤ q * st'.num * st.den

/-- Original unguarded universal multiplicative step oracle from raw Part 3.
    **DEFECT:** Impossible for every `0 < p` (see `defect_factorMultOracle_refuted`). -/
def factorMultOracle (K V_min p q : Nat) : Prop :=
  ∀ st : FactorState, V_min ≤ st.den →
    ∃ st' : FactorState, factorVolStep K st st' ∧ factorMultStep p q st st'

/-- Universal additive step-oracle counterpart on `FactorState`.
    **DEFECT:** Impossible for every `0 < p` (see `defect_factorAddOracle_refuted`). -/
def factorAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : FactorState, V_min ≤ st.den →
    ∃ st' : FactorState, factorVolStep K st st' ∧ factorAddStep p q st st'

/-- Original multi-round halting implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** The universal `stepOracle`
    premise quantifies over every `st : FactorState` with `V_min ≤ st.den`, including the
    full-density state `⟨V_min + 1, V_min + 1, _, _⟩`, which forces `p = 0`
    (`defect_raw_stepOracle_refuted`, `defect_factorMultOracle_iff_p_eq_zero`). Thus this
    implication holds only vacuously for every positive increment `0 < p`, and degenerates at
    `p = 0` to `q ^ T * init.num ≤ q ^ T * init.den` (`defect_p_eq_zero_conclusion_trivial`).
    See Part 4 for the non-vacuous corrected theorems. -/
theorem m03m04_unified_end_to_end_halting (K V_min p q T : Nat) (hK : 1 <= K)
    (init : FactorState) (hvol : V_min * K ^ T <= init.den)
    (stepOracle : ∀ st : FactorState, V_min <= st.den →
      ∃ st' : FactorState, st.den <= st'.den * K ∧ (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  have hbuild : ∀ t, V_min * K ^ t <= init.den →
      ∃ seq : Nat → FactorState, seq 0 = init ∧
        (∀ s, s < t → (seq s).den <= (seq (s + 1)).den * K) ∧
        (∀ s, s < t → (q + p) * (seq s).num * (seq (s + 1)).den <= q * (seq (s + 1)).num * (seq s).den) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => init, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hmono : K ^ k <= K ^ (k + 1) := by
        rw [Nat.pow_succ]
        have h1 := Nat.mul_le_mul_left (K ^ k) hK
        simp only [Nat.mul_one] at h1
        exact h1
      have hprev : V_min * K ^ k <= init.den :=
        Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hk
      match ih hprev with
      | ⟨seq, hseq0, hret, hinc⟩ =>
        have hsurv := factor_vol_survival (fun s => (seq s).den) K k hret
        rw [hseq0] at hsurv
        have hroom : V_min <= (seq k).den :=
          Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) (Nat.pow_pos (by omega))
        match stepOracle (seq k) hroom with
        | ⟨st_next, hnv, hni⟩ =>
          let seq' : Nat → FactorState := fun s => if s <= k then seq s else st_next
          refine ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
          · intro s hs
            by_cases hlt : s < k
            · have e1 : s <= k := by omega
              have e2 : s + 1 <= k := by omega
              simp [seq', e1, e2]
              exact hret s hlt
            · have he : s = k := by omega
              subst he
              simp [seq', Nat.not_succ_le_self]
              exact hnv
          · intro s hs
            by_cases hlt : s < k
            · have e1 : s <= k := by omega
              have e2 : s + 1 <= k := by omega
              simp [seq', e1, e2]
              exact hinc s hlt
            · have he : s = k := by omega
              subst he
              simp [seq', Nat.not_succ_le_self]
              exact hni
  match hbuild T hvol with
  | ⟨seq, hseq0, _, hinc⟩ =>
    have hprog := factor_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc
    have htop : q ^ T * (seq T).num * (seq 0).den <= (q ^ T * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
      have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by
        grind
      rw [hr] at h1
      exact h1
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-! #### Formal Defect Refutations for the Raw Universal Step Oracle -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative step `st → st'` between `FactorState`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state whose density strictly exceeds
    `q / (q + p)` (in particular, no full-density state `num = den` when `0 < p`) can have
    a valid multiplicative successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : FactorState)
    (hstep : factorMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Multiplicative Step Forces `p = 0`):**
    From any full-density `FactorState` (`st.num = st.den`), any multiplicative increment step
    forces `p = 0`. -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : FactorState)
    (hfull : st.num = st.den) (hstep : factorMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Unconditional Universal Multiplicative Oracle Collapse):**
    Even without assuming `1 ≤ K`, the raw universal step oracle `factorMultOracle K V_min p q`
    forces `p = 0` via the full-density witness `⟨V_min + 1, V_min + 1, _, _⟩`. -/
theorem defect_factorMultOracle_forces_p_zero (K V_min p q : Nat)
    (horacle : factorMultOracle K V_min p q) :
    p = 0 := by
  let stFull : FactorState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
  exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult

/-- **DEFECT CHARACTERIZATION 1 (Exact Universal Multiplicative Oracle Equivalence):**
    For all `K V_min p q : Nat` with `1 ≤ K`, the universal multiplicative step oracle of raw
    M087 holds if and only if `p = 0` (zero density increment). -/
theorem defect_factorMultOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    factorMultOracle K V_min p q ↔ p = 0 := by
  constructor
  · exact defect_factorMultOracle_forces_p_zero K V_min p q
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    exact ⟨st, hvol, by simp [factorMultStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 1 (Universal Multiplicative Oracle Refuted for Every `0 < p`):** -/
theorem defect_factorMultOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ factorMultOracle K V_min p q := by
  intro horacle
  have h0 : p = 0 := defect_factorMultOracle_forces_p_zero K V_min p q horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Exact Literal `stepOracle` Premise of Raw Part 3 Refuted):**
    For every `K V_min p q : Nat` with `0 < p`, the literal `stepOracle` premise of raw
    `m03m04_unified_end_to_end_halting` is unconditionally false. -/
theorem defect_raw_stepOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : FactorState, V_min <= st.den →
      ∃ st' : FactorState,
        st.den <= st'.den * K ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :=
  defect_factorMultOracle_refuted K V_min p q hp

/-- **DEFECT COMPLETENESS (Unique Satisfiable Case `p = 0` Is Trivial):**
    At `p = 0`, the conclusion of raw `m03m04_unified_end_to_end_halting` degenerates to an
    unconditional consequence of `init.hle` requiring neither `stepOracle`, `hvol`, nor `hK`. -/
theorem defect_p_eq_zero_conclusion_trivial (q T : Nat) (init : FactorState) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den := by
  simpa using Nat.mul_le_mul_left (q ^ T) init.hle

/-- **DEFECT OBSTRUCTION 4 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `FactorState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : FactorState)
    (hstep : factorAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  have h2 : (q * st.num + p * st.den) * st'.den ≤ (q * st.den) * st'.den := by
    rw [Nat.add_mul]
    exact Nat.le_trans hstep h1
  exact Nat.le_of_mul_le_mul_right h2 st'.hpos

/-- **DEFECT OBSTRUCTION 5 (Full-Density Additive Step Forces `p = 0`):** -/
theorem defect_full_density_add_forces_p_zero (p q : Nat) (st st' : FactorState)
    (hfull : st.num = st.den) (hstep : factorAddStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_add_step p q st st' hstep
  rw [hfull] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT CHARACTERIZATION 2 (Exact Universal Additive Oracle Equivalence):**
    For all `K V_min p q : Nat` with `1 ≤ K`, `factorAddOracle K V_min p q ↔ p = 0`. -/
theorem defect_factorAddOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    factorAddOracle K V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : FactorState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
    exact defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    exact ⟨st, hvol, by simp [factorAddStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 3 (Universal Additive Oracle Refuted for Every `0 < p`):** -/
theorem defect_factorAddOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ factorAddOracle K V_min p q := by
  intro horacle
  let stFull : FactorState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
  have h0 : p = 0 := defect_full_density_add_forces_p_zero p q stFull st' rfl hadd
  omega

/-- **FORMAL DEFECT REFUTATION 4 (Combined No-Universal-Oracle Theorem):**
    For every positive increment `0 < p`, NEITHER the universal additive step oracle NOR the
    universal multiplicative step oracle on `FactorState` can hold at any volume threshold `V_min`. -/
theorem defect_no_universal_oracle (K V_min p q : Nat) (hp : 0 < p) :
    ¬ factorAddOracle K V_min p q ∧ ¬ factorMultOracle K V_min p q :=
  ⟨defect_factorAddOracle_refuted K V_min p q hp, defect_factorMultOracle_refuted K V_min p q hp⟩

/-! ### Part 4: Honestly Repaired Multi-Round Halting Theorems (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-- Exact rational-free additive density progress recurrence for explicit finite paths. -/
theorem factor_add_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → q * num s * den (s + 1) + p * den s * den (s + 1) <= q * num (s + 1) * den s) →
      q * num 0 * den t + t * p * den 0 * den t <= q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := factor_add_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t <=
                 (q * num (t + 1) * den 0) * den t := by
      have e1 : (q * num 0 * den t + t * p * den 0 * den t) * den (t + 1) +
                p * den 0 * den (t + 1) * den t =
                (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t := by grind
      have e2 : (q * num t * den 0) * den (t + 1) + p * den 0 * den (t + 1) * den t =
                (q * num t * den (t + 1) + p * den t * den (t + 1)) * den 0 := by grind
      have e3 : q * num (t + 1) * den t * den 0 = (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-! #### Repair A: Explicit Finite-Path Multi-Round Halting & Volume-Floor Bounds (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Pure Finite-Path Multiplicative Density Halting):**
    Any explicit `T`-step multiplicative density-increment path `seq : Nat → FactorState` obeys
    `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`, with zero universal oracle premise. -/
theorem factor_multiplicative_path_corrected (p q T : Nat) (seq : Nat → FactorState)
    (hmult : ∀ s, s < T → factorMultStep p q (seq s) (seq (s + 1))) :
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  have hprog := factor_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult
  have htop : q ^ T * (seq T).num * (seq 0).den ≤ (q ^ T * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
    have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos

/-- **CORRECTED THEOREM A2 (Pure Finite-Path Additive Density Halting):**
    Any explicit `T`-step additive density-increment path `seq : Nat → FactorState` obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and `T * p ≤ q`, with zero
    universal oracle premise. -/
theorem factor_additive_path_corrected (p q T : Nat) (seq : Nat → FactorState)
    (hadd : ∀ s, s < T → factorAddStep p q (seq s) (seq (s + 1))) :
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hprog := factor_add_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hadd
  have htop : q * (seq T).num * (seq 0).den ≤ (q * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
    have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  have hmul : (q * (seq 0).num + T * p * (seq 0).den) * (seq T).den ≤
              (q * (seq 0).den) * (seq T).den := by
    rw [Nat.add_mul]
    exact Nat.le_trans hprog htop
  have h1 : q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den :=
    Nat.le_of_mul_le_mul_right hmul (seq T).hpos
  have h2 : (T * p) * (seq 0).den ≤ q * (seq 0).den := by omega
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 (seq 0).hpos⟩

/-- **CORRECTED THEOREM A3 (Coupled Finite-Path Volume Survival & Multiplicative Halting):**
    For any explicit `T`-step trajectory satisfying `factorVolStep K` and `factorMultStep p q`,
    every round `s ≤ T` obeys `(seq 0).den ≤ (seq s).den * K ^ s` AND the initial density obeys
    `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`. -/
theorem m03m04_finite_path_halting_corrected (K p q T : Nat) (seq : Nat → FactorState)
    (hvol : ∀ s, s < T → factorVolStep K (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → factorMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    exact factor_vol_survival (fun r => (seq r).den) K s (fun r hr => hvol r (by omega))
  · exact factor_multiplicative_path_corrected p q T seq hmult

/-- **CORRECTED THEOREM A4 (Finite-Path Volume-Floor Preservation):**
    Along any explicit `T`-step trajectory satisfying `factorVolStep K` with `1 ≤ K` and initial
    volume budget `V_min * K ^ T ≤ (seq 0).den`, every round `s ≤ T` remains at or above the
    volume threshold `V_min ≤ (seq s).den`. -/
theorem m03m04_finite_path_volume_floor_corrected (K V_min T : Nat) (hK : 1 ≤ K)
    (seq : Nat → FactorState)
    (hbudget : V_min * K ^ T ≤ (seq 0).den)
    (hvol : ∀ s, s < T → factorVolStep K (seq s) (seq (s + 1))) :
    ∀ s, s ≤ T → V_min ≤ (seq s).den := by
  intro s hs
  have hsurv := factor_vol_survival (fun r => (seq r).den) K s (fun r hr => hvol r (by omega))
  have hpow_le : K ^ s ≤ K ^ T := Nat.pow_le_pow_right (by omega) hs
  have hprev : V_min * K ^ s ≤ (seq 0).den :=
    Nat.le_trans (Nat.mul_le_mul_left V_min hpow_le) hbudget
  have hpos : 0 < K ^ s := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos

/-- **CORRECTED THEOREM A5 (Coupled Finite-Path Volume Survival & Additive Halting):**
    For any explicit `T`-step trajectory satisfying `factorVolStep K` and `factorAddStep p q`,
    every round `s ≤ T` obeys `(seq 0).den ≤ (seq s).den * K ^ s`, the initial density obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den`, and `T * p ≤ q`. -/
theorem m03m04_finite_path_additive_halting_corrected (K p q T : Nat) (seq : Nat → FactorState)
    (hvol : ∀ s, s < T → factorVolStep K (seq s) (seq (s + 1)))
    (hadd : ∀ s, s < T → factorAddStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧
    T * p ≤ q := by
  have hhalt := factor_additive_path_corrected p q T seq hadd
  refine ⟨?_, hhalt.1, hhalt.2⟩
  intro s hs
  exact factor_vol_survival (fun r => (seq r).den) K s (fun r hr => hvol r (by omega))

/-! #### Repair B: Bounded-Density Universal Step Oracles & Ceiling-Hit Dichotomy -/

/-- Bounded-density multiplicative step oracle: requires a density jump by factor `(q + p) / q`
    only on states with volume `V_min ≤ st.den` AND below the exact achievable ceiling
    `(q + p) * st.num ≤ q * st.den`. Satisfiable for every `1 ≤ K` and `0 < q` (see
    `nonvacuity_factorBoundedMultOracle`). -/
def factorBoundedMultOracle (K V_min p q : Nat) : Prop :=
  ∀ st : FactorState,
    V_min ≤ st.den →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : FactorState, factorVolStep K st st' ∧ factorMultStep p q st st'

/-- Bounded-density additive step oracle: requires an additive density jump `+ p / q` only on
    states with volume `V_min ≤ st.den` AND below the exact achievable ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `1 ≤ K` and `0 < q` (see
    `nonvacuity_factorBoundedAddOracle`). -/
def factorBoundedAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : FactorState,
    V_min ≤ st.den →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : FactorState, factorVolStep K st st' ∧ factorAddStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Multiplicative Trajectory Dichotomy):**
    Given `1 ≤ K`, `init : FactorState`, a `factorBoundedMultOracle K V_min p q`, and
    `V_min * K ^ T ≤ init.den`, EITHER:
    (1) a full `T`-step multiplicative trajectory exists (hence
        `(q + p) ^ T * init.num ≤ q ^ T * init.den`), OR
    (2) at some round `t < T`, a `t`-step trajectory reaches a state `seq t` still at or above
        `V_min` whose density strictly exceeds the ceiling `q / (q + p)`
        (`q * (seq t).den < (q + p) * (seq t).num`). -/
theorem m03m04_build_trajectory_bounded_mult_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : FactorState) (oracle : factorBoundedMultOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → FactorState,
        seq 0 = init ∧
        (∀ s, s < T → factorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → factorMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → FactorState,
        seq 0 = init ∧
        (∀ s, s < t → factorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → factorMultStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hmono : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hvol
    rcases m03m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hmult⟩ | ⟨t, ht, seq, hseq0, hret, hmult, hroom, hhi⟩
    · have hsurv := factor_vol_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_mult⟩
        let seq' : Nat → FactorState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hret s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_vol
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hmult s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_mult
      · have hhi : q * (seq T).den < (q + p) * (seq T).num := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hret, hmult, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hret, hmult, hroom, hhi⟩

/-- **CORRECTED THEOREM B2 (Bounded-Density Multiplicative High-Density Ceiling Exit):**
    If `init` satisfies `q ^ T * init.den < (q + p) ^ T * init.num` and `V_min * K ^ T ≤ init.den`
    with `1 ≤ K`, then any `factorBoundedMultOracle` MUST produce a round `t < T` with
    `V_min ≤ (seq t).den` and density strictly exceeding `q / (q + p)`. -/
theorem m03m04_unified_bounded_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : FactorState) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : factorBoundedMultOracle K V_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → FactorState,
      seq 0 = init ∧
      (∀ s, s < t → factorVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → factorMultStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases m03m04_build_trajectory_bounded_mult_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hmult⟩ | hhit
  · exfalso
    have hhalt := factor_multiplicative_path_corrected p q T seq hmult
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-- **CORRECTED THEOREM B3 (Bounded-Density Additive Trajectory Dichotomy):**
    Given `1 ≤ K`, `init : FactorState`, a `factorBoundedAddOracle K V_min p q`, and
    `V_min * K ^ T ≤ init.den`, EITHER a full `T`-step additive trajectory exists OR some round
    `t < T` reaches `V_min ≤ (seq t).den` with `q * (seq t).den < q * (seq t).num + p * (seq t).den`. -/
theorem m03m04_build_trajectory_bounded_add_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : FactorState) (oracle : factorBoundedAddOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → FactorState,
        seq 0 = init ∧
        (∀ s, s < T → factorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → factorAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → FactorState,
        seq 0 = init ∧
        (∀ s, s < t → factorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → factorAddStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hmono : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hvol
    rcases m03m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hadd⟩ | ⟨t, ht, seq, hseq0, hret, hadd, hroom, hhi⟩
    · have hsurv := factor_vol_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_add⟩
        let seq' : Nat → FactorState := fun s => if s ≤ T then seq s else st_next
        refine Or.inl ⟨seq', by simp [seq', hseq0], ?_, ?_⟩
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hret s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_vol
        · intro s hs
          by_cases hlt : s < T
          · have e1 : s ≤ T := by omega
            have e2 : s + 1 ≤ T := by omega
            simp [seq', e1, e2]
            exact hadd s hlt
          · have heq : s = T := by omega
            subst heq
            simp [seq', Nat.not_succ_le_self]
            exact hnext_add
      · have hhi : q * (seq T).den < q * (seq T).num + p * (seq T).den := by omega
        exact Or.inr ⟨T, Nat.lt_succ_self T, seq, hseq0, hret, hadd, hroom, hhi⟩
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, seq, hseq0, hret, hadd, hroom, hhi⟩

/-- **CORRECTED THEOREM B4 (Bounded-Density Additive High-Density Ceiling Exit):**
    If `init` satisfies `q * init.den < q * init.num + T * p * init.den` and
    `V_min * K ^ T ≤ init.den` with `1 ≤ K`, then any `factorBoundedAddOracle` MUST produce a
    round `t < T` with `V_min ≤ (seq t).den` and density strictly exceeding `1 - p / q`. -/
theorem m03m04_unified_bounded_add_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : FactorState) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : factorBoundedAddOracle K V_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → FactorState,
      seq 0 = init ∧
      (∀ s, s < t → factorVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → factorAddStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases m03m04_build_trajectory_bounded_add_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (factor_additive_path_corrected p q T seq hadd).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : FactorState → Prop`) Multi-Round Halting Engine -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Multi-Round Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : FactorState → Prop`
    (modeling e.g. `k`-AP-free subsets inside ambient factors) eliminates the full-density
    contradiction of the raw universal oracle while preserving multi-round trajectory construction
    whenever `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem m03m04_build_trajectory_invariant_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (P : FactorState → Prop) (init : FactorState) (hinitP : P init)
    (stepOracleP : ∀ st : FactorState,
      P st →
      V_min ≤ st.den →
      ∃ st' : FactorState,
        P st' ∧ factorVolStep K st st' ∧ factorMultStep p q st st') :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      ∃ seq : Nat → FactorState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → factorVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → factorMultStep p q (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hmono : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul_left (K ^ T) hK
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hvol
    rcases m03m04_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
      stepOracleP T hprev with ⟨seq, hseq0, hP, hret, hmult⟩
    have hsurv := factor_vol_survival (fun s => (seq s).den) K T hret
    rw [hseq0] at hsurv
    have hpos : 0 < K ^ T := Nat.pow_pos (by omega)
    have hroom : V_min ≤ (seq T).den :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_vol, hnext_mult⟩
    let seq' : Nat → FactorState := fun s => if s ≤ T then seq s else st_next
    refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
    · intro s _
      by_cases hle : s ≤ T
      · simp [seq', hle]
        exact hP s hle
      · simp [seq', hle]
        exact hnextP
    · intro s hs
      by_cases hlt : s < T
      · have e1 : s ≤ T := by omega
        have e2 : s + 1 ≤ T := by omega
        simp [seq', e1, e2]
        exact hret s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_vol
    · intro s hs
      by_cases hlt : s < T
      · have e1 : s ≤ T := by omega
        have e2 : s + 1 ≤ T := by omega
        simp [seq', e1, e2]
        exact hmult s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_mult

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Multi-Round Halting Theorem):**
    Drop-in non-vacuous replacement for raw `m03m04_unified_end_to_end_halting`:
    for any invariant `P` satisfied by `init` and preserved by `stepOracleP`, whenever `1 ≤ K`
    and `V_min * K ^ T ≤ init.den`, we have `(q + p) ^ T * init.num ≤ q ^ T * init.den`. -/
theorem m03m04_unified_halting_invariant_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (P : FactorState → Prop) (init : FactorState) (hinitP : P init)
    (hvol : V_min * K ^ T ≤ init.den)
    (stepOracleP : ∀ st : FactorState,
      P st →
      V_min ≤ st.den →
      ∃ st' : FactorState,
        P st' ∧ factorVolStep K st st' ∧ factorMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases m03m04_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
    stepOracleP T hvol with ⟨seq, hseq0, _, _, hmult⟩
  have hhalt := factor_multiplicative_path_corrected p q T seq hmult
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity & Sharpness Witnesses for All Unconditional & Corrected Theorems -/

/-- Concrete prime-`5` Varnavides witness (`p = 5, M = 3, k = 3, R = 2`, `A = {0, 1, 2, 3} ⊆ Z/5Z`)
    jointly certifying ALL hypotheses of `m03m04_prime_varnavides_supersaturation` and
    `m03m04_prime_varnavides_pos_nontriv_kAP` (`5 * 2 = 10 < 12 = 3 * |A|`, forcing
    `0 < T_k_nontriv 5 3 A`, with exact value `T_k_nontriv 5 3 A = 8`). -/
theorem nonvacuity_m03m04_prime_varnavides_Z5 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 2 || x == 3
    (∀ r, 0 < r → r < 5 → ∃ inv, (r * inv) % 5 = 1) ∧
    (∀ B : Nat → Bool, IsKAPFreeInt 3 3 B → cardInt 3 B <= 2) ∧
    cardInt 5 A = 4 ∧
    5 * 2 < 3 * cardInt 5 A ∧
    T_k_nontriv 5 3 A = 8 := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro r hr0 hr5
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
  · intro B hfree
    simp only [cardInt, natFinSum]
    cases h0 : B 0 <;> cases h1 : B 1 <;> cases h2 : B 2
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exfalso
      apply hfree 0 1 (by decide) (by decide)
      intro r hr
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa using h2

/-- Concrete 2-step positive-increment trajectory (`1/4 → 2/4 → 4/4`) simultaneously satisfying
    `factorAddStep 1 4` and `factorMultStep 1 1` for `s < 2` and ending at density 1. -/
theorem nonvacuity_factor_attainable_steps :
    ∃ seq : Nat → FactorState,
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      (∀ s, s < 2 → factorAddStep 1 4 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → factorMultStep 1 1 (seq s) (seq (s + 1))) := by
  let seq : Nat → FactorState := fun s =>
    if s = 0 then ⟨1, 4, by decide, by decide⟩
    else if s = 1 then ⟨2, 4, by decide, by decide⟩
    else ⟨4, 4, by decide, by decide⟩
  refine ⟨seq, rfl, rfl, ?_, ?_⟩
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> simp [seq, factorAddStep]
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> simp [seq, factorMultStep]

/-- Concrete 2-step positive-increment finite-path witness (`4/16 → 4/8 → 4/4`, `K = 2, V_min = 4,
    p = 1, q = 1, T = 2`) attaining exact equality in BOTH volume survival (`16 = 4 * 2^2`) and
    multiplicative halting (`(1 + 1)^2 * 4 = 1^2 * 16`). -/
theorem nonvacuity_m03m04_finite_path_corrected :
    ∃ seq : Nat → FactorState,
      (seq 0).num = 4 ∧ (seq 0).den = 16 ∧
      4 * 2 ^ 2 ≤ (seq 0).den ∧
      (∀ s, s < 2 → factorVolStep 2 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → factorMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (1 + 1) ^ 2 * (seq 0).num = 1 ^ 2 * (seq 0).den := by
  let s0 : FactorState := ⟨4, 16, by decide, by decide⟩
  let s1 : FactorState := ⟨4, 8, by decide, by decide⟩
  let s2 : FactorState := ⟨4, 4, by decide, by decide⟩
  let seq : Nat → FactorState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, by decide, ?_, ?_, by decide⟩
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> simp [seq, s0, s1, s2, factorVolStep]
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> simp [seq, s0, s1, s2, factorMultStep]

/-- Universal non-vacuity of `factorBoundedMultOracle`: satisfiable for ALL `1 ≤ K`, `0 < q`,
    `V_min`, and arbitrarily large positive increments `p > 0` (in sharp contrast to raw
    `factorMultOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_factorBoundedMultOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    factorBoundedMultOracle K V_min p q := by
  intro st _ hcap
  let st' : FactorState := ⟨(q + p) * st.num, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', factorVolStep]
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega : 0 < K)
    have h2 : st.den ≤ st.den * (q * K) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = q * st.den * K := by grind
    rw [h3] at h2
    exact h2
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Universal non-vacuity of `factorBoundedAddOracle`: satisfiable for ALL `1 ≤ K`, `0 < q`,
    `V_min`, and arbitrarily large positive additive increments `p > 0`. -/
theorem nonvacuity_factorBoundedAddOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    factorBoundedAddOracle K V_min p q := by
  intro st _ hcap
  let st' : FactorState := ⟨q * st.num + p * st.den, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', factorVolStep]
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega : 0 < K)
    have h2 : st.den ≤ st.den * (q * K) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = q * st.den * K := by grind
    rw [h3] at h2
    exact h2
  · change q * st.num * (q * st.den) + p * st.den * (q * st.den) ≤
      q * (q * st.num + p * st.den) * st.den
    have heq : q * st.num * (q * st.den) + p * st.den * (q * st.den) =
        q * (q * st.num + p * st.den) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for `m03m04_unified_bounded_hits_ceiling_corrected` with
    `K = 2, V_min = 4, p = 1, q = 1, T = 2` and initial density `12/16 = 3/4 > (1/2)^2`. -/
theorem nonvacuity_m03m04_bounded_hits_ceiling :
    ∃ init : FactorState,
      4 * 2 ^ 2 ≤ init.den ∧
      factorBoundedMultOracle 2 4 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num := by
  let init : FactorState := ⟨12, 16, by decide, by decide⟩
  exact ⟨init, by decide,
    nonvacuity_factorBoundedMultOracle 2 4 1 1 (by decide) (by decide),
    by simp [init]⟩

/-- Concrete non-vacuity witness for `m03m04_unified_halting_invariant_corrected` with positive
    multiplicative increment `p = 1 > 0` (`K = 2, V_min = 4, q = 1, T = 2`):
    the 4-state chain `2/16 → 2/8 → 2/4 → 2/2` falls below the volume threshold `V_min = 4`
    at the full-density endpoint (`den = 2 < 4`), making the positive-step `P`-oracle jointly
    satisfiable with `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem nonvacuity_m03m04_invariant_corrected :
    ∃ (P : FactorState → Prop) (init : FactorState),
      P init ∧
      4 * 2 ^ 2 ≤ init.den ∧
      (∀ st : FactorState, P st → 4 ≤ st.den →
        ∃ st' : FactorState, P st' ∧ factorVolStep 2 st st' ∧ factorMultStep 1 1 st st') := by
  let s0 : FactorState := ⟨2, 16, by decide, by decide⟩
  let s1 : FactorState := ⟨2, 8, by decide, by decide⟩
  let s2 : FactorState := ⟨2, 4, by decide, by decide⟩
  let s3 : FactorState := ⟨2, 2, by decide, by decide⟩
  let P : FactorState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, by decide, ?_⟩
  intro st hP hroom
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, factorVolStep], by simp [s0, s1, factorMultStep]⟩
  · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, factorVolStep], by simp [s1, s2, factorMultStep]⟩
  · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, factorVolStep], by simp [s2, s3, factorMultStep]⟩
  · exfalso
    simp [s3] at hroom

end Erdos142.M03M04VarnavidesUnified
