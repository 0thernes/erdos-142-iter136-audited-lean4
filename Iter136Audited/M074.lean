set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M074 — Kelley–Meka `L^{2^{p+1}}` Moment Amplification, Odd-`N` 3-AP Variance Excess & Compression Halting Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `S5_KelleyMeka_Compression_Core.lean` (Module 74, namespace `Erdos142.S5KelleyMekaCompression`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (Lean 4.36.0 tactic/rewrite incompatibilities, `Int.ofNat_pos.mpr`, and two mathematically false intermediate proof sub-claims in Part 1)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies all original statements of Module 74, formally refutes its mathematical
defects, and proves non-vacuous corrected versions:

1. **Finite Sums, Power-of-2 Jensen CS & Odd-`N` Modular Bijections (Part 1 — Verified Verbatim + Two Raw Proof Sub-Claim Refutations):**
   Unconditionally proves all 19 original Part 1 theorems verbatim (`intFinSum_congr` through
   `intFinSum_mod_double_eq`). Two mathematically false intermediate sub-claims in the raw proofs
   are formally refuted and repaired:
   * `defect_int_cs_1d_branch_refuted`: raw `int_cs_1d` split on `Int.le_total 1 S`, falsely
     asserting `1 ≤ -S` under `S ≠ 0 ∧ S ≤ 1` (false at `S = 1`); repaired via `Int.le_total 0 S`.
   * `defect_mod_double_inv_at_one_refuted`: raw `intFinSum_mod_double_eq` claimed
     `(2 * ((N + 1) / 2)) % N = 1` for all odd `N`, which is false at `N = 1` (`2 % 1 = 0 ≠ 1`);
     repaired by splitting `N = 1` before invoking the modular inverse.
2. **Exact Kelley–Meka `L^{2^{p+1}}` Moment Amplification & Odd-`N` 3-AP Variance Excess (Part 2 — Verified Verbatim + Exact 3-AP-Free Specialization):**
   Unconditionally proves both headline `Z/NZ` additive-combinatorics inequalities verbatim:
   * `km_rep_energy_moment_amplification`:
     `(E_addZ N A) ^ (2 ^ p) ≤ N ^ (2 ^ p - 1) * ∑_{s < N} (repSum N A s) ^ (2 ^ (p + 1))`
     for every `N, p : Nat` and `A : Nat → Bool`.
   * `km_3ap_variance_amplification_oddN`:
     `(N * T3_Z N A - |A|^3)^2 ≤ |A| * (N - |A|) * (N * E_addZ N A - |A|^4)`
     for every odd `N` and `A : Nat → Bool`.
   * Also proves the exact rational-free 3-AP-free energy excess corollary
     `km_3ap_free_energy_excess_oddN` and instantiates both inequalities on the concrete
     super-`√N` 3-AP-free set `{0, 1, 3} ⊆ Z/7Z` (`nonvacuity_km_3ap_variance_and_moment_Z7`).
3. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Compression Step Oracle):**
   In the original extract, `s5_km_compression_halting_theorem` assumes a universal step oracle
   quantifying over **all** `st : KMState` with `V_min ≤ st.den`, demanding a successor `st'` with
   `st.den ≤ st'.den * M ^ C` and `(q + p) * st.num * st'.den ≤ q * st'.num * st.den`.
   Because `KMState` includes full-density states (`num = den = V_min + 1`), and more generally
   every state above the sharp multiplicative ceiling `q * st.den < (q + p) * st.num`, NO valid
   successor `st'` with `st'.num ≤ st'.den` can exist whenever `0 < p`.
   * Formally characterized and refuted in `defect_above_ceiling_no_mult_step`,
     `defect_full_density_mult_forces_p_zero`, `defect_kmStepOracle_forces_p_zero`,
     `defect_kmStepOracle_iff_p_eq_zero` (`kmStepOracle ↔ p = 0` for `1 ≤ M`),
     `defect_kmStepOracle_refuted`, `defect_raw_stepOracle_refuted`,
     `defect_p_eq_zero_conclusion_trivial`, and additive counterparts
     `defect_above_ceiling_no_add_step`, `defect_kmAddStepOracle_iff_p_eq_zero`, and
     `defect_kmAddStepOracle_refuted`.
   * Consequently, while `km_vol_pow_survival`, `km_mult_progress`, and the raw implication
     `s5_km_compression_halting_theorem` are preserved and proved verbatim, raw
     `s5_km_compression_halting_theorem` is **vacuous for every positive density increment `0 < p`**
     and collapses at `p = 0` to the trivial consequence `q ^ T * init.num ≤ q ^ T * init.den` of
     `init.hle`.
4. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements, each paired with explicit
   positive-step (`0 < p`, `0 < q`, `0 < T`) non-vacuity witnesses:
   * **Explicit finite-path compression bounds** (`s5_km_finite_path_compression_corrected`,
     `s5_km_finite_path_volume_floor_corrected`): deduce exact volume survival at every round
     `s ≤ T`, volume-floor preservation `V_min ≤ (seq s).den`, and the multiplicative halting
     inequality `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den` for any explicit `T`-step path
     with zero universal oracle premise.
   * **Bounded-density universal step oracle & ceiling-hit dichotomy** (`kmBoundedMultOracle`,
     `s5_km_build_trajectory_bounded_corrected`,
     `s5_km_compression_bounded_hits_ceiling_corrected`): guard the universal oracle by the exact
     achievable ceiling `(q + p) * st.num ≤ q * st.den` (proved universally satisfiable for every
     `1 ≤ M` and `0 < q` in `nonvacuity_kmBoundedMultOracle`), and prove that either a full
     `T`-round trajectory exists or some round `t < T` reaches a high-density state above the
     ceiling while remaining at or above `V_min`.
   * **Invariant-guarded compression halting engine** (`s5_km_build_trajectory_invariant_corrected`,
     `s5_km_compression_halting_invariant_corrected`): restrict the step oracle to states
     satisfying an explicit invariant `P : KMState → Prop`, verified non-vacuous for `p = 1 > 0`
     via an explicit finite-chain witness (`nonvacuity_s5_km_invariant_corrected`).

Part 2 formalizes unconditional finite `Z/NZ` inequalities; Parts 3–5 formalize abstract
volume-survival and density-increment halting recursion only. This module does **not** formalize
Bohr sets, Kelley–Meka sifting/almost-periodicity, single-round density increments from `L^{2^p}`
moments, or any asymptotic exponent (`θ_3 = 1/12`, `1/6`, or `1/2`) for `r_3(N)` or `r_k(N)`.
-/

namespace Erdos142.S5KelleyMekaCompression

/-! ### Part 1: Finite Sums, Power-of-2 Jensen CS & Odd-`N` Modular Bijections -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intFinSum f k + f k

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i = g i) → intFinSum f k = intFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intFinSum_zero : ∀ k, intFinSum (fun _ => (0 : Int)) k = 0
  | 0 => rfl
  | k + 1 => by simp [intFinSum, intFinSum_zero k]

theorem intFinSum_add (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i + g i) k = intFinSum f k + intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g k]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => f i * c) k = intFinSum f k * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f k]
    grind

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k]
    grind

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) :
    0 <= intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
    ∀ M, x0 < M → intFinSum (fun i => if i = x0 then g i else 0) M = g x0
  | 0, h => absurd h (Nat.not_lt_zero x0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = x0
    · subst heq
      have hz : intFinSum (fun i => if i = M then g i else 0) M = 0 := by
        calc intFinSum (fun i => if i = M then g i else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun i hi => by
                have hne : i ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · simp [heq, intFinSum_indicator g x0 M (by omega)]

theorem intFinSum_split (f : Nat → Int) (a : Nat) :
    ∀ b, intFinSum f (a + b) = intFinSum f a + intFinSum (fun i => f (a + i)) b
  | 0 => by simp [intFinSum]
  | b + 1 => by
    have he : a + (b + 1) = (a + b) + 1 := by omega
    rw [he]
    simp only [intFinSum]
    rw [intFinSum_split f a b]
    omega

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

theorem int_pow_nonneg {x : Int} (hx : 0 <= x) : ∀ p, 0 <= x ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx p) hx

theorem int_pow_le_pow {a b : Int} (ha : 0 <= a) (hab : a <= b) : ∀ p, a ^ p <= b ^ p
  | 0 => by simp
  | p + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_le_pow ha hab p) hab ha (int_pow_nonneg (by omega) p)

/-- **PART 1 PROOF-SUBCLAIM DEFECT REFUTATION 1 (Raw `int_cs_1d` Branch Split):**
    Raw `int_cs_1d` split on `Int.le_total 1 S` and asserted `1 ≤ -S` in the `S ≤ 1` branch
    under `S ≠ 0`, which is false at `S = 1`. Repaired in `int_cs_1d` below via `Int.le_total 0 S`. -/
theorem defect_int_cs_1d_branch_refuted :
    ¬ (∀ S : Int, S ≠ 0 → S ≤ 1 → 1 ≤ -S) := by
  intro h
  have h1 : (1 : Int) ≤ -(1 : Int) := h 1 (by decide) (by decide)
  omega

theorem int_cs_1d (a b : Nat → Int) (m : Nat) :
    (intFinSum (fun i => a i * b i) m) * (intFinSum (fun i => a i * b i) m) <=
    (intFinSum (fun i => a i * a i) m) * (intFinSum (fun i => b i * b i) m) := by
  let S := intFinSum (fun i => a i * b i) m
  let A := intFinSum (fun i => a i * a i) m
  let B := intFinSum (fun i => b i * b i) m
  have hA : 0 <= A := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hB : 0 <= B := intFinSum_nonneg m (fun _ _ => int_sq_nonneg _)
  have hq : ∀ t s : Int, 0 <= (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
    intro t s
    have hnn := intFinSum_nonneg m (fun i _ => int_sq_nonneg (t * a i + s * b i))
    have he : intFinSum (fun i => (t * a i + s * b i) * (t * a i + s * b i)) m =
              (t * t) * A + 2 * (t * s) * S + (s * s) * B := by
      rw [intFinSum_congr m (fun i _ => by grind : ∀ i, i < m →
            (t * a i + s * b i) * (t * a i + s * b i) =
            (t * t) * (a i * a i) + 2 * (t * s) * (a i * b i) + (s * s) * (b i * b i)),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [he] at hnn
    exact hnn
  by_cases hB0 : B = 0
  · have h1 := hq 1 (-(A + 1) * S)
    simp only [hB0, Int.mul_zero, Int.add_zero] at h1
    have hS0 : S = 0 := by
      by_cases hnz : S = 0
      · exact hnz
      · have hsq : 1 <= S * S := by
          match Int.le_total 0 S with
          | Or.inl h =>
            have h1s : 1 <= S := by omega
            have hmul := Int.mul_le_mul h1s h1s (by omega) (by omega)
            omega
          | Or.inr h =>
            have hn : 1 <= -S := by omega
            have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
            have hre : (-S) * (-S) = S * S := by grind
            omega
        have hm : (A + 1) * 1 <= (A + 1) * (S * S) :=
          Int.mul_le_mul_of_nonneg_left hsq (by omega)
        have hre : 1 * 1 * A + 2 * (1 * (-(A + 1) * S)) * S = A - 2 * ((A + 1) * (S * S)) := by
          grind
        rw [hre] at h1
        omega
    change S * S <= A * B
    rw [hS0, hB0]
    simp
  · have hBpos : 0 < B := by omega
    have h1 := hq B (-S)
    have hid : (B * B) * A + 2 * (B * (-S)) * S + ((-S) * (-S)) * B = B * (A * B - S * S) := by
      grind
    rw [hid] at h1
    by_cases hle : S * S <= A * B
    · exact hle
    · exfalso
      have hneg : B * (A * B - S * S) < 0 := Int.mul_neg_of_pos_of_neg hBpos (by omega)
      omega

theorem int_cs_1d_const (b : Nat → Int) (m : Nat) :
    intFinSum b m * intFinSum b m <= (m : Int) * intFinSum (fun i => b i * b i) m := by
  have h := int_cs_1d (fun _ => 1) b m
  simp only [Int.one_mul, intFinSum_const, Int.mul_one] at h
  exact h

theorem int_sum_pow2p_le (N : Nat) :
    ∀ p (g : Nat → Int),
      (intFinSum g N) ^ (2 ^ p) <= ((N : Int) ^ (2 ^ p - 1)) * intFinSum (fun h => (g h) ^ (2 ^ p)) N
  | 0, g => by
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.pow_succ]
    exact Int.le_refl _
  | p + 1, g => by
    have hcs := int_cs_1d_const g N
    have hpow := int_pow_le_pow (int_sq_nonneg (intFinSum g N)) hcs (2 ^ p)
    have ih := int_sum_pow2p_le N p (fun h => g h * g h)
    have hl : (intFinSum g N) ^ (2 ^ (p + 1)) = (intFinSum g N * intFinSum g N) ^ (2 ^ p) := by
      have he : 2 ^ (p + 1) = 2 * 2 ^ p := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_mul]
      congr 1
      grind
    rw [← hl, Int.mul_pow] at hpow
    have hcomb := Int.le_trans hpow
      (Int.mul_le_mul_of_nonneg_left ih (int_pow_nonneg (Int.natCast_nonneg N) (2 ^ p)))
    have hNpow : (N : Int) ^ (2 ^ p) * (N : Int) ^ (2 ^ p - 1) = (N : Int) ^ (2 ^ (p + 1) - 1) := by
      rw [← Int.pow_add]
      congr 1
      have hpos : 1 <= 2 ^ p := Nat.one_le_pow p 2 (by omega)
      rw [Nat.pow_succ]
      omega
    rw [← Int.mul_assoc, hNpow] at hcomb
    have hcon : intFinSum (fun h => (g h * g h) ^ (2 ^ p)) N =
                intFinSum (fun h => (g h) ^ (2 ^ (p + 1))) N := by
      apply intFinSum_congr N
      intro h _
      have he : 2 ^ (p + 1) = 2 * 2 ^ p := by
        rw [Nat.pow_succ]
        omega
      rw [he, Int.pow_mul]
      congr 1
      grind
    rw [hcon] at hcomb
    exact hcomb

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    dsimp only [r]
    rw [Nat.add_mod x t N, Nat.add_mod x (t % N) N, Nat.mod_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hsplit_lhs : intFinSum (fun x => f ((x + r) % N)) N =
      intFinSum (fun x => f ((x + r) % N)) a + intFinSum (fun i => f ((a + i + r) % N)) r := by
    conv => lhs; arg 2; rw [hsplit]
    exact intFinSum_split (fun x => f ((x + r) % N)) a r
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  have hsplit_rhs : intFinSum f N = intFinSum f r + intFinSum (fun x => f (r + x)) a := by
    conv => lhs; arg 2; rw [(by omega : N = r + a)]
    exact intFinSum_split f r a
  rw [hsplit_lhs, h1, h2, hsplit_rhs, Int.add_comm]

/-- **PART 1 PROOF-SUBCLAIM DEFECT REFUTATION 2 (Raw `intFinSum_mod_double_eq` Inverse at `N = 1`):**
    Raw `intFinSum_mod_double_eq` asserted `(2 * ((N + 1) / 2)) % N = 1` for all odd `N` before
    splitting off `N = 1`, which is false at `N = 1` because `(2 * 1) % 1 = 0 ≠ 1`.
    Repaired in `intFinSum_mod_double_eq` below by splitting `N = 1` first. -/
theorem defect_mod_double_inv_at_one_refuted :
    ¬ (∀ N : Nat, N % 2 = 1 → (2 * ((N + 1) / 2)) % N = 1) := by
  intro h
  have h1 : (2 * ((1 + 1) / 2)) % 1 = 1 := h 1 (by decide)
  omega

theorem intFinSum_mod_double_eq (N : Nat) (hodd : N % 2 = 1) (f : Nat → Int) :
    intFinSum (fun y => f ((2 * y) % N)) N = intFinSum f N := by
  have hN : 0 < N := by omega
  by_cases hN1 : N = 1
  · subst hN1
    simp [intFinSum]
  · let inv := (N + 1) / 2
    have hinv : (2 * inv) % N = 1 := by
      have he : 2 * inv = 1 + N := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hbij : ∀ x y, x < N → y < N → ((2 * x) % N = y ↔ x = (inv * y) % N) := by
      intro x y hx hy
      constructor
      · intro heq
        have h1 : (inv * (2 * x)) % N = (inv * y) % N := by
          rw [Nat.mul_mod inv (2 * x) N, heq, Nat.mul_mod inv y N, Nat.mod_eq_of_lt hy]
        have h2 : (inv * (2 * x)) % N = x := by
          have ha : inv * (2 * x) = (2 * inv) * x := by grind
          rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
        rw [h2] at h1
        exact h1
      · intro heq
        subst heq
        rw [Nat.mul_mod 2 ((inv * y) % N) N, Nat.mod_mod, ← Nat.mul_mod]
        have ha : 2 * (inv * y) = (2 * inv) * y := by grind
        rw [ha, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    have h1 : intFinSum (fun x => f ((2 * x) % N)) N =
              intFinSum (fun x => intFinSum (fun y => if y = (2 * x) % N then f y else 0) N) N := by
      apply intFinSum_congr N
      intro x _
      exact (intFinSum_indicator f ((2 * x) % N) N (Nat.mod_lt _ hN)).symm
    rw [h1, intFinSum_swap]
    apply intFinSum_congr N
    intro y hy
    have h2 : ∀ x, x < N →
        (if y = (2 * x) % N then f y else 0) = if x = (inv * y) % N then f y else 0 := by
      intro x hx
      split <;> split
      · rfl
      · rename_i hEq1 hNe2
        exact absurd ((hbij x y hx hy).mp hEq1.symm) hNe2
      · rename_i hNe1 hEq2
        exact absurd ((hbij x y hx hy).mpr hEq2).symm hNe1
      · rfl
    rw [intFinSum_congr N h2,
        intFinSum_indicator (fun _ => f y) ((inv * y) % N) N (Nat.mod_lt _ hN)]

/-! ### Part 2: Exact Kelley–Meka `L^{2^{p+1}}` Moment Amplification & 3-AP-Free Variance Excess -/

def indZ (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0
def cardZ (N : Nat) (A : Nat → Bool) : Int := intFinSum (indZ A) N
def repSum (N : Nat) (A : Nat → Bool) (s : Nat) : Int :=
  intFinSum (fun x => indZ A x * indZ A ((s + (N - x % N)) % N)) N
def E_addZ (N : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun s => repSum N A s * repSum N A s) N
def T3_Z (N : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun y => indZ A y * repSum N A ((2 * y) % N)) N

/-- **MAIN S5-UPPER THEOREM 1 (EXACT KELLEY–MEKA `L^{2^{p+1}}` MOMENT AMPLIFICATION)**:
    `(E_add(A)) ^ (2^p) <= N ^ (2^p - 1) * ∑_{s < N} (r_{A+A}(s)) ^ (2^(p + 1))`
    for every `N, p : Nat` and `A : Nat → Bool`. -/
theorem km_rep_energy_moment_amplification (N p : Nat) (A : Nat → Bool) :
    (E_addZ N A) ^ (2 ^ p) <=
      ((N : Int) ^ (2 ^ p - 1)) * intFinSum (fun s => (repSum N A s) ^ (2 ^ (p + 1))) N := by
  unfold E_addZ
  have h := int_sum_pow2p_le N p (fun s => repSum N A s * repSum N A s)
  have hc : intFinSum (fun s => (repSum N A s * repSum N A s) ^ (2 ^ p)) N =
            intFinSum (fun s => (repSum N A s) ^ (2 ^ (p + 1))) N := by
    apply intFinSum_congr N
    intro s _
    have he : 2 ^ (p + 1) = 2 * 2 ^ p := by
      rw [Nat.pow_succ]
      omega
    rw [he, Int.pow_mul]
    congr 1
    grind
  rw [hc] at h
  exact h

/-- **MAIN S5-UPPER THEOREM 2 (EXACT ODD-`N` PHYSICAL-SPACE VARIANCE AMPLIFICATION ON `Z/NZ`)**:
    For every odd `N` and every `A ⊆ Z/NZ`:
      `(N * T_3(A) - |A|^3)^2 <= |A| * (N - |A|) * (N * E_add(A) - |A|^4)`. -/
theorem km_3ap_variance_amplification_oddN (N : Nat) (hodd : N % 2 = 1) (A : Nat → Bool) :
    ((N : Int) * T3_Z N A - cardZ N A * cardZ N A * cardZ N A) *
    ((N : Int) * T3_Z N A - cardZ N A * cardZ N A * cardZ N A) <=
      cardZ N A * ((N : Int) - cardZ N A) *
        ((N : Int) * E_addZ N A - cardZ N A * cardZ N A * cardZ N A * cardZ N A) := by
  have hN : 0 < N := by omega
  let α := cardZ N A
  have hsum_r : intFinSum (repSum N A) N = α * α := by
    unfold repSum α cardZ
    rw [intFinSum_swap]
    rw [← intFinSum_mul_right]
    apply intFinSum_congr N
    intro x _
    rw [intFinSum_mul_left]
    congr 1
    exact intFinSum_mod_add_eq N hN (indZ A) (N - x % N)
  have hsum_r2 : intFinSum (fun y => repSum N A ((2 * y) % N)) N = α * α := by
    rw [intFinSum_mod_double_eq N hodd (repSum N A)]
    exact hsum_r
  have hsum_r2sq :
      intFinSum (fun y => repSum N A ((2 * y) % N) * repSum N A ((2 * y) % N)) N = E_addZ N A :=
    intFinSum_mod_double_eq N hodd (fun s => repSum N A s * repSum N A s)
  let u : Nat → Int := fun y => (N : Int) * indZ A y - α
  let v : Nat → Int := fun y => (N : Int) * repSum N A ((2 * y) % N) - α * α
  have hcs := int_cs_1d u v N
  have hS : intFinSum (fun y => u y * v y) N = (N : Int) * ((N : Int) * T3_Z N A - α * α * α) := by
    have hpt : ∀ y, y < N → u y * v y =
        ((N : Int) * (N : Int)) * (indZ A y * repSum N A ((2 * y) % N)) +
        (-((N : Int) * (α * α))) * indZ A y +
        (-((N : Int) * α)) * repSum N A ((2 * y) % N) + α * (α * α) := fun _ _ => by
      unfold u v
      grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_add, intFinSum_add,
        intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left, intFinSum_const, hsum_r2]
    have hc : intFinSum (indZ A) N = α := rfl
    have ht : intFinSum (fun y => indZ A y * repSum N A ((2 * y) % N)) N = T3_Z N A := rfl
    rw [hc, ht]
    grind
  have hU : intFinSum (fun y => u y * u y) N = (N : Int) * (α * ((N : Int) - α)) := by
    have hpt : ∀ y, y < N →
        u y * u y = (((N : Int) * (N : Int) - 2 * (N : Int) * α) * indZ A y) + α * α := fun y _ => by
      unfold u indZ
      cases A y <;> grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_mul_left, intFinSum_const]
    have hc : intFinSum (indZ A) N = α := rfl
    rw [hc]
    grind
  have hV : intFinSum (fun y => v y * v y) N =
      (N : Int) * ((N : Int) * E_addZ N A - α * α * α * α) := by
    have hpt : ∀ y, y < N → v y * v y =
        ((N : Int) * (N : Int)) * (repSum N A ((2 * y) % N) * repSum N A ((2 * y) % N)) +
        (-(2 * (N : Int) * (α * α))) * repSum N A ((2 * y) % N) + (α * α) * (α * α) := fun _ _ => by
      unfold v
      grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left,
        intFinSum_const, hsum_r2sq, hsum_r2]
    grind
  rw [hS, hU, hV] at hcs
  have hN2_pos : (0 : Int) < (N : Int) * (N : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hN) (Int.natCast_pos.mpr hN)
  have hL :
      ((N : Int) * ((N : Int) * T3_Z N A - α * α * α)) *
      ((N : Int) * ((N : Int) * T3_Z N A - α * α * α)) =
      ((N : Int) * (N : Int)) *
        (((N : Int) * T3_Z N A - α * α * α) * ((N : Int) * T3_Z N A - α * α * α)) := by
    grind
  have hR :
      ((N : Int) * (α * ((N : Int) - α))) *
      ((N : Int) * ((N : Int) * E_addZ N A - α * α * α * α)) =
      ((N : Int) * (N : Int)) *
        (α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)) := by
    grind
  rw [hL, hR] at hcs
  by_cases hle :
      ((N : Int) * T3_Z N A - α * α * α) * ((N : Int) * T3_Z N A - α * α * α) <=
        α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) <
        ((N : Int) * T3_Z N A - α * α * α) * ((N : Int) * T3_Z N A - α * α * α)) hN2_pos
    omega

/-- Exact rational-free 3-AP-free energy-excess specialization of `km_3ap_variance_amplification_oddN`:
    when `A ⊆ Z/NZ` (odd `N`) is nonempty (`0 < |A|`) and 3-AP-free (`T3_Z N A = |A|`),
      `|A| * (|A|^2 - N)^2 ≤ (N - |A|) * (N * E_add(A) - |A|^4)`. -/
theorem km_3ap_free_energy_excess_oddN (N : Nat) (hodd : N % 2 = 1) (A : Nat → Bool)
    (hcard : 0 < cardZ N A) (hfree : T3_Z N A = cardZ N A) :
    cardZ N A * (cardZ N A * cardZ N A - (N : Int)) * (cardZ N A * cardZ N A - (N : Int)) ≤
      ((N : Int) - cardZ N A) *
        ((N : Int) * E_addZ N A - cardZ N A * cardZ N A * cardZ N A * cardZ N A) := by
  have hvar := km_3ap_variance_amplification_oddN N hodd A
  rw [hfree] at hvar
  let α := cardZ N A
  have hL :
      ((N : Int) * α - α * α * α) * ((N : Int) * α - α * α * α) =
      α * (α * (α * α - (N : Int)) * (α * α - (N : Int))) := by
    grind
  have hR :
      α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) =
      α * (((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)) := by
    grind
  change ((N : Int) * α - α * α * α) * ((N : Int) * α - α * α * α) ≤
      α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) at hvar
  rw [hL, hR] at hvar
  change α * (α * α - (N : Int)) * (α * α - (N : Int)) ≤
      ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)
  by_cases hle :
      α * (α * α - (N : Int)) * (α * α - (N : Int)) ≤
        ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)
  · exact hle
  · exfalso
    have hαpos : 0 < α := hcard
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) <
        α * (α * α - (N : Int)) * (α * α - (N : Int))) hαpos
    omega

/-! ### Part 3: Original Compression Halting Statements (Preserved Verbatim) & Formal Defect Refutation -/

structure KMState where
  num : Nat
  den : Nat
  hpos : 0 < den
  hle  : num <= den

theorem km_vol_pow_survival (vol : Nat → Nat) (M C : Nat) :
    ∀ t, (∀ s, s < t → vol s <= vol (s + 1) * M ^ C) → vol 0 <= vol t * M ^ (C * t)
  | 0, _ => by simp
  | t + 1, hstep => by
    have ih := km_vol_pow_survival vol M C t (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have h1 := Nat.mul_le_mul_right (M ^ (C * t)) hst
    have hp : vol (t + 1) * M ^ C * M ^ (C * t) = vol (t + 1) * M ^ (C * (t + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add]
      grind
    rw [hp] at h1
    exact Nat.le_trans ih h1

theorem km_mult_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := km_mult_progress num den p q t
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

/-- Single-round volume survival relation `st.den ≤ st'.den * M ^ C`. -/
def kmVolStep (M C : Nat) (st st' : KMState) : Prop :=
  st.den ≤ st'.den * M ^ C

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def kmMultStep (p q : Nat) (st st' : KMState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def kmAddStep (p q : Nat) (st st' : KMState) : Prop :=
  (q * st.num + p * st.den) * st'.den ≤ q * st'.num * st.den

/-- Original unguarded universal multiplicative step oracle from raw Part 3.
    **DEFECT:** Impossible for every `0 < p` (see `defect_kmStepOracle_refuted`). -/
def kmStepOracle (M C V_min p q : Nat) : Prop :=
  ∀ st : KMState, V_min ≤ st.den →
    ∃ st' : KMState, kmVolStep M C st st' ∧ kmMultStep p q st st'

/-- Universal additive counterpart of raw Part 3's unguarded step oracle.
    **DEFECT:** Impossible for every `0 < p` (see `defect_kmAddStepOracle_refuted`). -/
def kmAddStepOracle (M C V_min p q : Nat) : Prop :=
  ∀ st : KMState, V_min ≤ st.den →
    ∃ st' : KMState, kmVolStep M C st st' ∧ kmAddStep p q st st'

/-- Original compression halting implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** The universal `stepOracle`
    premise quantifies over every `st : KMState` with `V_min ≤ st.den`, including the full-density
    state `⟨V_min + 1, V_min + 1, _, _⟩`, which forces `p = 0` (`defect_raw_stepOracle_refuted`,
    `defect_kmStepOracle_iff_p_eq_zero`). Thus this implication holds only vacuously for every
    positive increment `0 < p`, and degenerates at `p = 0` to `q ^ T * init.num ≤ q ^ T * init.den`
    (`defect_p_eq_zero_conclusion_trivial`). See Part 4 for the non-vacuous corrected theorems. -/
theorem s5_km_compression_halting_theorem (M C V_min p q T : Nat) (hM : 1 <= M)
    (init : KMState) (hvol : V_min * M ^ (C * T) <= init.den)
    (stepOracle : ∀ st : KMState, V_min <= st.den →
      ∃ st' : KMState,
        st.den <= st'.den * M ^ C ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) :
    (q + p) ^ T * init.num <= q ^ T * init.den := by
  have hbuild : ∀ t, V_min * M ^ (C * t) <= init.den →
      ∃ seq : Nat → KMState,
        seq 0 = init ∧
        (∀ s, s < t → (seq s).den <= (seq (s + 1)).den * M ^ C) ∧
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
      have hmono : M ^ (C * k) <= M ^ (C * (k + 1)) := by
        rw [Nat.mul_succ, Nat.pow_add]
        have h1 : 1 <= M ^ C := Nat.one_le_pow C M (by omega)
        have h2 := Nat.mul_le_mul_left (M ^ (C * k)) h1
        simp only [Nat.mul_one] at h2
        exact h2
      have hprev : V_min * M ^ (C * k) <= init.den :=
        Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hk
      match ih hprev with
      | ⟨seq, hseq0, hret, hinc⟩ =>
        have hsurv := km_vol_pow_survival (fun s => (seq s).den) M C k hret
        rw [hseq0] at hsurv
        have hpos : 0 < M ^ (C * k) := Nat.pow_pos (by omega)
        have hroom : V_min <= (seq k).den :=
          Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
        match stepOracle (seq k) hroom with
        | ⟨st_next, hnv, hni⟩ =>
          let seq' : Nat → KMState := fun s => if s <= k then seq s else st_next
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
    have hprog := km_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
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

/-! #### Formal Defect Refutations for the Raw Universal Compression Step Oracle -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative step `st → st'` between `KMState`s forces
    `(q + p) * st.num ≤ q * st.den`. Equivalently, NO state whose density strictly exceeds
    `q / (q + p)` (in particular, no full-density state `num = den` when `0 < p`) can have
    any valid multiplicative successor. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : KMState)
    (hstep : kmMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Forces `p = 0`):**
    From any full-density `KMState` (`st.num = st.den`), any multiplicative increment step forces
    `p = 0`. -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : KMState)
    (hfull : st.num = st.den) (hstep : kmMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Unconditional Universal Oracle Collapse):**
    Even without assuming `1 ≤ M`, the raw universal step oracle `kmStepOracle M C V_min p q`
    forces `p = 0` via the full-density state `⟨V_min + 1, V_min + 1, _, _⟩`. -/
theorem defect_kmStepOracle_forces_p_zero (M C V_min p q : Nat)
    (horacle : kmStepOracle M C V_min p q) :
    p = 0 := by
  let stFull : KMState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
  exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult

/-- **DEFECT CHARACTERIZATION (Exact `OracleCases.compression_74` Equivalence):**
    For all `M C V_min p q : Nat` with `1 ≤ M`, the universal multiplicative oracle `kmStepOracle`
    of raw M074 holds if and only if `p = 0` (zero density increment). -/
theorem defect_kmStepOracle_iff_p_eq_zero (M C V_min p q : Nat) (hM : 1 ≤ M) :
    kmStepOracle M C V_min p q ↔ p = 0 := by
  constructor
  · exact defect_kmStepOracle_forces_p_zero M C V_min p q
  · intro hp st _
    have hpow : 1 ≤ M ^ C := Nat.one_le_pow C M (by omega)
    have hvol : st.den ≤ st.den * M ^ C := by
      simpa using Nat.mul_le_mul_left st.den hpow
    exact ⟨st, hvol, by simp [kmMultStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 1 (Universal Multiplicative Oracle Refuted for Every `0 < p`):** -/
theorem defect_kmStepOracle_refuted (M C V_min p q : Nat) (hp : 0 < p) :
    ¬ kmStepOracle M C V_min p q := by
  intro horacle
  have h0 : p = 0 := defect_kmStepOracle_forces_p_zero M C V_min p q horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Exact Literal `stepOracle` Premise of Raw Part 3 Refuted):**
    For every `M C V_min p q : Nat` with `0 < p`, the literal `stepOracle` premise of raw
    `s5_km_compression_halting_theorem` is false. -/
theorem defect_raw_stepOracle_refuted (M C V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : KMState, V_min <= st.den →
      ∃ st' : KMState,
        st.den <= st'.den * M ^ C ∧
        (q + p) * st.num * st'.den <= q * st'.num * st.den) := by
  intro hraw
  exact defect_kmStepOracle_refuted M C V_min p q hp hraw

/-- **DEFECT COMPLETENESS (The Only Satisfiable Case `p = 0` Is Trivial):**
    Together with `defect_raw_stepOracle_refuted`, this shows that raw
    `s5_km_compression_halting_theorem` is vacuous for every `0 < p` and collapses at `p = 0` to
    an unconditional consequence of `init.hle` requiring neither `stepOracle` nor `hvol`. -/
theorem defect_p_eq_zero_conclusion_trivial (q T : Nat) (init : KMState) :
    (q + 0) ^ T * init.num ≤ q ^ T * init.den := by
  simpa using Nat.mul_le_mul_left (q ^ T) init.hle

/-- **DEFECT OBSTRUCTION 4 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `KMState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : KMState)
    (hstep : kmAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT CHARACTERIZATION (Additive Universal Oracle):**
    For `1 ≤ M`, the universal additive oracle `kmAddStepOracle` holds if and only if `p = 0`. -/
theorem defect_kmAddStepOracle_iff_p_eq_zero (M C V_min p q : Nat) (hM : 1 ≤ M) :
    kmAddStepOracle M C V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : KMState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
    have hceil := defect_above_ceiling_no_add_step p q stFull st' hadd
    have hp0 : p * (V_min + 1) = 0 := by
      dsimp only [stFull] at hceil
      omega
    by_cases hp : p = 0
    · exact hp
    · have hpos : 0 < p * (V_min + 1) := Nat.mul_pos (by omega) (Nat.succ_pos V_min)
      omega
  · intro hp st _
    have hpow : 1 ≤ M ^ C := Nat.one_le_pow C M (by omega)
    have hvol : st.den ≤ st.den * M ^ C := by
      simpa using Nat.mul_le_mul_left st.den hpow
    exact ⟨st, hvol, by simp [kmAddStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 3 (Universal Additive Oracle Refuted for Every `0 < p`):** -/
theorem defect_kmAddStepOracle_refuted (M C V_min p q : Nat) (hp : 0 < p) :
    ¬ kmAddStepOracle M C V_min p q := by
  intro horacle
  let stFull : KMState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
  have hceil := defect_above_ceiling_no_add_step p q stFull st' hadd
  have hpos : 0 < p * (V_min + 1) := Nat.mul_pos hp (Nat.succ_pos V_min)
  dsimp only [stFull] at hceil
  omega

/-! ### Part 4: Honestly Repaired Compression Halting Theorems (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Compression Bounds (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Explicit Finite-Path Compression Halting Bound):**
    For any explicit `T`-step trajectory `seq : Nat → KMState` satisfying `kmVolStep M C` and
    `kmMultStep p q` for all `s < T`, every round `s ≤ T` satisfies the exact exponential volume
    survival inequality `(seq 0).den ≤ (seq s).den * M ^ (C * s)`, and the initial density obeys
    `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den` — with zero universal oracle premise. -/
theorem s5_km_finite_path_compression_corrected (M C p q T : Nat)
    (seq : Nat → KMState)
    (hvol : ∀ s, s < T → kmVolStep M C (seq s) (seq (s + 1)))
    (hmult : ∀ s, s < T → kmMultStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * M ^ (C * s)) ∧
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  constructor
  · intro s hs
    exact km_vol_pow_survival (fun k => (seq k).den) M C s (fun k hk => hvol k (by omega))
  · have hprog := km_mult_progress (fun k => (seq k).num) (fun k => (seq k).den) p q T
      (fun k _ => (seq k).hpos) hmult
    have htop : q ^ T * (seq T).num * (seq 0).den ≤ (q ^ T * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
      have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by
        grind
      rw [hr] at h1
      exact h1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos

/-- **CORRECTED THEOREM A2 (Finite-Path Volume-Floor Preservation):**
    Along any explicit `T`-step trajectory satisfying `kmVolStep M C` with `1 ≤ M` and initial
    volume budget `V_min * M ^ (C * T) ≤ (seq 0).den`, every round `s ≤ T` remains above the
    volume threshold `V_min ≤ (seq s).den`. -/
theorem s5_km_finite_path_volume_floor_corrected (M C V_min T : Nat) (hM : 1 ≤ M)
    (seq : Nat → KMState)
    (hbudget : V_min * M ^ (C * T) ≤ (seq 0).den)
    (hvol : ∀ s, s < T → kmVolStep M C (seq s) (seq (s + 1))) :
    ∀ s, s ≤ T → V_min ≤ (seq s).den := by
  intro s hs
  have hsurv := km_vol_pow_survival (fun k => (seq k).den) M C s (fun k hk => hvol k (by omega))
  have hexp : C * s ≤ C * T := Nat.mul_le_mul_left C hs
  have hpow_le : M ^ (C * s) ≤ M ^ (C * T) := Nat.pow_le_pow_right (by omega) hexp
  have hprev : V_min * M ^ (C * s) ≤ (seq 0).den :=
    Nat.le_trans (Nat.mul_le_mul_left V_min hpow_le) hbudget
  have hpos : 0 < M ^ (C * s) := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos

/-! #### Repair B: Bounded-Density Universal Step Oracle & High-Density Ceiling-Hit Dichotomy -/

/-- Bounded-density multiplicative step oracle: requires a density jump by factor `(q + p) / q`
    only on states with volume `V_min ≤ st.den` AND below the exact achievable density ceiling
    `(q + p) * st.num ≤ q * st.den`. Satisfiable for every `1 ≤ M` and `0 < q` (see
    `nonvacuity_kmBoundedMultOracle`). -/
def kmBoundedMultOracle (M C V_min p q : Nat) : Prop :=
  ∀ st : KMState,
    V_min ≤ st.den →
    (q + p) * st.num ≤ q * st.den →
    ∃ st' : KMState, kmVolStep M C st st' ∧ kmMultStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Compression Trajectory Dichotomy):**
    Given `1 ≤ M`, `init : KMState`, a bounded-density oracle `kmBoundedMultOracle M C V_min p q`,
    and `V_min * M ^ (C * T) ≤ init.den`, EITHER:
    (1) a full `T`-step compression trajectory from `init` exists (hence
        `(q + p) ^ T * init.num ≤ q ^ T * init.den`), OR
    (2) at some round `t < T`, a `t`-step trajectory reaches a state `seq t` still at or above
        `V_min` whose density strictly exceeds the ceiling `q / (q + p)`
        (`q * (seq t).den < (q + p) * (seq t).num`). -/
theorem s5_km_build_trajectory_bounded_corrected (M C V_min p q : Nat) (hM : 1 ≤ M)
    (init : KMState) (oracle : kmBoundedMultOracle M C V_min p q) :
    ∀ T,
      V_min * M ^ (C * T) ≤ init.den →
      (∃ seq : Nat → KMState,
        seq 0 = init ∧
        (∀ s, s < T → kmVolStep M C (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → kmMultStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → KMState,
        seq 0 = init ∧
        (∀ s, s < t → kmVolStep M C (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → kmMultStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < (q + p) * (seq t).num)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hmono : M ^ (C * T) ≤ M ^ (C * (T + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add]
      have h1 : 1 ≤ M ^ C := Nat.one_le_pow C M (by omega)
      simpa using Nat.mul_le_mul_left (M ^ (C * T)) h1
    have hprev : V_min * M ^ (C * T) ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hvol
    rcases s5_km_build_trajectory_bounded_corrected M C V_min p q hM init oracle T hprev with
      ⟨seq, hseq0, hret, hmult⟩ | ⟨t, ht, seq, hseq0, hret, hmult, hroom, hhi⟩
    · have hsurv := km_vol_pow_survival (fun s => (seq s).den) M C T hret
      rw [hseq0] at hsurv
      have hpos : 0 < M ^ (C * T) := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
      by_cases hcap : (q + p) * (seq T).num ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_mult⟩
        let seq' : Nat → KMState := fun s => if s ≤ T then seq s else st_next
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

/-- **CORRECTED THEOREM B2 (Bounded-Density High-Density Ceiling Exit):**
    If `init` has initial density strictly exceeding `(q / (q + p)) ^ T`, i.e.,
    `q ^ T * init.den < (q + p) ^ T * init.num`, and `V_min * M ^ (C * T) ≤ init.den` with `1 ≤ M`,
    then any `kmBoundedMultOracle` MUST produce a round `t < T` with `V_min ≤ (seq t).den` and
    density strictly exceeding the ceiling `q / (q + p)`. -/
theorem s5_km_compression_bounded_hits_ceiling_corrected (M C V_min p q T : Nat) (hM : 1 ≤ M)
    (init : KMState) (hvol : V_min * M ^ (C * T) ≤ init.den)
    (oracle : kmBoundedMultOracle M C V_min p q)
    (hdense : q ^ T * init.den < (q + p) ^ T * init.num) :
    ∃ t, t < T ∧ ∃ seq : Nat → KMState,
      seq 0 = init ∧
      (∀ s, s < t → kmVolStep M C (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → kmMultStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < (q + p) * (seq t).num := by
  rcases s5_km_build_trajectory_bounded_corrected M C V_min p q hM init oracle T hvol with
    ⟨seq, hseq0, hret, hmult⟩ | hhit
  · exfalso
    have hhalt := (s5_km_finite_path_compression_corrected M C p q T seq hret hmult).2
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : KMState → Prop`) Compression Halting Engine -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Compression Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : KMState → Prop`
    (modeling e.g. 3-AP-free instances on structured subsets) eliminates the full-density
    contradiction of the raw universal oracle while preserving multi-round trajectory
    construction whenever `P init` and `V_min * M ^ (C * T) ≤ init.den`. -/
theorem s5_km_build_trajectory_invariant_corrected (M C V_min p q : Nat) (hM : 1 ≤ M)
    (P : KMState → Prop) (init : KMState) (hinitP : P init)
    (stepOracleP : ∀ st : KMState,
      P st →
      V_min ≤ st.den →
      ∃ st' : KMState,
        P st' ∧ kmVolStep M C st st' ∧ kmMultStep p q st st') :
    ∀ T,
      V_min * M ^ (C * T) ≤ init.den →
      ∃ seq : Nat → KMState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → kmVolStep M C (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → kmMultStep p q (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hmono : M ^ (C * T) ≤ M ^ (C * (T + 1)) := by
      rw [Nat.mul_succ, Nat.pow_add]
      have h1 : 1 ≤ M ^ C := Nat.one_le_pow C M (by omega)
      simpa using Nat.mul_le_mul_left (M ^ (C * T)) h1
    have hprev : V_min * M ^ (C * T) ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hmono) hvol
    rcases s5_km_build_trajectory_invariant_corrected M C V_min p q hM P init hinitP
      stepOracleP T hprev with ⟨seq, hseq0, hP, hret, hmult⟩
    have hsurv := km_vol_pow_survival (fun s => (seq s).den) M C T hret
    rw [hseq0] at hsurv
    have hpos : 0 < M ^ (C * T) := Nat.pow_pos (by omega)
    have hroom : V_min ≤ (seq T).den :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_vol, hnext_mult⟩
    let seq' : Nat → KMState := fun s => if s ≤ T then seq s else st_next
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

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Compression Halting Theorem):**
    Drop-in non-vacuous replacement for raw `s5_km_compression_halting_theorem`:
    for any invariant `P` satisfied by `init` and preserved by `stepOracleP`, whenever
    `1 ≤ M` and `V_min * M ^ (C * T) ≤ init.den`, we have
    `(q + p) ^ T * init.num ≤ q ^ T * init.den`. -/
theorem s5_km_compression_halting_invariant_corrected (M C V_min p q T : Nat) (hM : 1 ≤ M)
    (P : KMState → Prop) (init : KMState) (hinitP : P init)
    (hvol : V_min * M ^ (C * T) ≤ init.den)
    (stepOracleP : ∀ st : KMState,
      P st →
      V_min ≤ st.den →
      ∃ st' : KMState,
        P st' ∧ kmVolStep M C st st' ∧ kmMultStep p q st st') :
    (q + p) ^ T * init.num ≤ q ^ T * init.den := by
  rcases s5_km_build_trajectory_invariant_corrected M C V_min p q hM P init hinitP
    stepOracleP T hvol with ⟨seq, hseq0, _, hret, hmult⟩
  have hhalt := (s5_km_finite_path_compression_corrected M C p q T seq hret hmult).2
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity Witnesses for All Unconditional & Corrected Theorems -/

/-- Concrete `Z/7Z` super-`√N` 3-AP-free witness (`A = {0, 1, 3}`, `|A| = 3 > √7`) exercising
    `km_3ap_variance_amplification_oddN`, `km_3ap_free_energy_excess_oddN`, and
    `km_rep_energy_moment_amplification` (`p = 1`) with strictly positive energy excess
    `7 * E_add(A) - |A|^4 = 105 - 81 = 24 > 0`. -/
theorem nonvacuity_km_3ap_variance_and_moment_Z7 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    7 % 2 = 1 ∧
    cardZ 7 A = 3 ∧
    T3_Z 7 A = 3 ∧
    E_addZ 7 A = 15 ∧
    (7 : Int) * E_addZ 7 A - cardZ 7 A * cardZ 7 A * cardZ 7 A * cardZ 7 A = 24 ∧
    (E_addZ 7 A) ^ (2 ^ 1) = 225 ∧
    ((7 : Int) ^ (2 ^ 1 - 1)) * intFinSum (fun s => (repSum 7 A s) ^ (2 ^ 2)) 7 = 357 := by
  decide

/-- Concrete 2-step positive-increment finite-path witness (`4/16 → 4/8 → 4/4`, `M = 2, C = 1,
    V_min = 4, p = 1, q = 1, T = 2`) attaining exact equality in both volume survival
    (`16 = 4 * 2^(1*2)`) and multiplicative halting (`(1 + 1)^2 * 4 = 1^2 * 16`). -/
theorem nonvacuity_s5_km_finite_path_corrected :
    ∃ seq : Nat → KMState,
      (seq 0).num = 4 ∧ (seq 0).den = 16 ∧
      4 * 2 ^ (1 * 2) ≤ (seq 0).den ∧
      (∀ s, s < 2 → kmVolStep 2 1 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → kmMultStep 1 1 (seq s) (seq (s + 1))) ∧
      (1 + 1) ^ 2 * (seq 0).num = 1 ^ 2 * (seq 0).den := by
  let s0 : KMState := ⟨4, 16, by decide, by decide⟩
  let s1 : KMState := ⟨4, 8, by decide, by decide⟩
  let s2 : KMState := ⟨4, 4, by decide, by decide⟩
  let seq : Nat → KMState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, by decide, ?_, ?_, by decide⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, kmVolStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, kmMultStep]

/-- Universal non-vacuity of `kmBoundedMultOracle`: satisfiable for ALL parameters with
    `1 ≤ M` and `0 < q`, including arbitrarily large positive multiplicative jumps `p > 0`
    (in sharp contrast to raw `kmStepOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_kmBoundedMultOracle (M C V_min p q : Nat) (hM : 1 ≤ M) (hq : 0 < q) :
    kmBoundedMultOracle M C V_min p q := by
  intro st _ hcap
  let st' : KMState := ⟨(q + p) * st.num, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', kmVolStep]
    have h1 : 1 ≤ q * M ^ C := Nat.mul_pos hq (Nat.pow_pos (by omega : 0 < M))
    have h2 : st.den ≤ st.den * (q * M ^ C) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * M ^ C) = q * st.den * M ^ C := by grind
    rw [h3] at h2
    exact h2
  · change (q + p) * st.num * (q * st.den) ≤ q * ((q + p) * st.num) * st.den
    have heq : (q + p) * st.num * (q * st.den) = q * ((q + p) * st.num) * st.den := by grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for `s5_km_compression_bounded_hits_ceiling_corrected` with
    `M = 2, C = 1, V_min = 4, p = 1, q = 1, T = 2` and initial density `12/16 = 3/4 > (1/2)^2`. -/
theorem nonvacuity_s5_km_bounded_hits_ceiling :
    ∃ init : KMState,
      4 * 2 ^ (1 * 2) ≤ init.den ∧
      kmBoundedMultOracle 2 1 4 1 1 ∧
      1 ^ 2 * init.den < (1 + 1) ^ 2 * init.num := by
  let init : KMState := ⟨12, 16, by decide, by decide⟩
  exact ⟨init, by decide,
    nonvacuity_kmBoundedMultOracle 2 1 4 1 1 (by decide) (by decide),
    by simp [init]⟩

/-- Concrete non-vacuity witness for `s5_km_compression_halting_invariant_corrected` with positive
    multiplicative increment `p = 1 > 0` (`M = 2, C = 1, V_min = 4, q = 1, T = 2`):
    the 4-state chain `2/16 → 2/8 → 2/4 → 2/2` falls below the volume threshold `V_min = 4`
    at the full-density endpoint (`den = 2 < 4`), making the positive-step `P`-oracle jointly
    satisfiable with `P init` and `V_min * M ^ (C * T) ≤ init.den`. -/
theorem nonvacuity_s5_km_invariant_corrected :
    ∃ (P : KMState → Prop) (init : KMState),
      P init ∧
      4 * 2 ^ (1 * 2) ≤ init.den ∧
      (∀ st : KMState, P st → 4 ≤ st.den →
        ∃ st' : KMState, P st' ∧ kmVolStep 2 1 st st' ∧ kmMultStep 1 1 st st') := by
  let s0 : KMState := ⟨2, 16, by decide, by decide⟩
  let s1 : KMState := ⟨2, 8, by decide, by decide⟩
  let s2 : KMState := ⟨2, 4, by decide, by decide⟩
  let s3 : KMState := ⟨2, 2, by decide, by decide⟩
  let P : KMState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, by decide, ?_⟩
  intro st hP hroom
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, kmVolStep], by simp [s0, s1, kmMultStep]⟩
  · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, kmVolStep], by simp [s1, s2, kmMultStep]⟩
  · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, kmVolStep], by simp [s2, s3, kmMultStep]⟩
  · exfalso
    simp [s3] at hroom

end Erdos142.S5KelleyMekaCompression
