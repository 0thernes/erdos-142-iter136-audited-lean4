set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M086 — Odd-`N` 3-AP-Free Additive-Energy Floor & Roth/Bohr Multi-Round Halting Audit

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Original Extract:** `M01_Z_RothBohr_EndToEnd_Core.lean` (Module 86, namespace `Erdos142.M01ZRothBohrEndToEnd`)
* **Original Raw Lean 4.36.0 Compile:** `FAIL` (Lean 4.36.0 tactic/rewrite incompatibilities, removed `Int.ofNat_pos.mpr`, single-line `;` tactic chaining parsed inside `by omega`/`by simp`, redundant `; grind` in `bohr_add_progress`, and a false `S ≤ 1` proof branch sub-claim in `int_cs_1d`)
* **Audit Verdict:** `REVISED_DEFECT_REFUTED`
* **Epistemic Class:** `E_FormalizedKnown`

## Honest Scope & Epistemic Boundary

Erdős Problem #142 remains **open**. This standalone zero-Mathlib Lean 4.36.0 Core module audits,
repairs, and verifies all 19 original theorem statements of Module 86, formally refutes its
mathematical defects, and proves non-vacuous corrected versions:

1. **Finite Sums, 1D Cauchy–Schwarz & Odd-`N` Modular Bijections (Part 1 — Verified Verbatim + Raw Proof Sub-Claim Refutation):**
   Unconditionally proves all 15 original Part 1 theorems verbatim (`intFinSum_congr` through
   `intFinSum_mod_double_eq`). One mathematically false intermediate proof sub-claim in raw Part 1
   is formally refuted and repaired:
   * `defect_int_cs_1d_branch_refuted`: raw `int_cs_1d` split on `Int.le_total 1 S` and asserted
     `1 ≤ -S` under `S ≠ 0 ∧ S ≤ 1`, which is false at `S = 1`; repaired via `Int.le_total 0 S`.
2. **Exact Odd-`N` 3-AP-Free Additive-Energy Floor on `Z/NZ` (Part 2 — Verified Verbatim + Sharpness & General Variance):**
   Unconditionally proves the general odd-`N` physical-space variance inequality
   `m01_3ap_variance_oddN` and the verbatim headline theorem `m01_3ap_free_energy_floor_oddN`:
   for every odd `N` and nonempty 3-AP-free `A ⊆ Z/NZ` (`0 < |A|`, `T3_Z N A = |A|`),
     `|A| * (|A|^2 - N)^2 ≤ (N - |A|) * (N * E_add(A) - |A|^4)`,
   together with its strict energy-excess corollary `m01_3ap_free_strict_energy_excess_oddN`, a
   sharp exact-equality witness `{0, 1} ⊆ Z/3Z`, and a super-`√N` witness `{0, 1, 3} ⊆ Z/7Z`.
3. **CRITICAL DEFECT FOUND & FORMALLY REFUTED in Raw Part 3 (Impossible Universal Additive Step Oracle):**
   In raw Part 3, `m01_roth_additive_bohr_end_to_end` assumes a universal `stepOracle` quantifying
   over **all** `st : BohrState` with `V_min ≤ st.den`, demanding a successor `st' : BohrState`
   with `st.den ≤ st'.den * K` and
   `q * st.num * st'.den + p * st.den * st'.den ≤ q * st'.num * st.den`.
   Because `BohrState` includes full-density states at every volume threshold (specifically
   `⟨V_min + 1, V_min + 1, _, _⟩`), and more generally every state above the sharp additive
   ceiling `q * st.den < q * st.num + p * st.den`, NO valid successor `st'` with `st'.num ≤ st'.den`
   can exist whenever `0 < p`.
   * Formally characterized and refuted in `defect_above_ceiling_no_add_step`,
     `defect_full_density_add_forces_p_zero`, `defect_bohrAddOracle_forces_p_zero`,
     `defect_bohrAddOracle_iff_p_eq_zero` (`bohrAddOracle ↔ p = 0` for `1 ≤ K`),
     `defect_bohrAddOracle_refuted`, `defect_raw_stepOracle_refuted` (exact literal negation of raw
     `m01_roth_additive_bohr_end_to_end`'s `stepOracle`), and `defect_p_eq_zero_conclusion_trivial`,
     along with multiplicative counterparts (`defect_above_ceiling_no_mult_step`,
     `defect_full_density_mult_forces_p_zero`, `defect_bohrMultOracle_iff_p_eq_zero`,
     `defect_bohrMultOracle_refuted`, and `defect_no_universal_add_or_mult_oracle`).
   * Consequently, while `bohr_vol_survival`, `bohr_add_progress`, and the raw implication
     `m01_roth_additive_bohr_end_to_end` are preserved and proved verbatim, raw
     `m01_roth_additive_bohr_end_to_end` is **vacuously true for every positive increment `0 < p`**
     and degenerates at `p = 0` to the trivial consequence `q * init.num ≤ q * init.den` of
     `init.hle`.
4. **Honest Non-Vacuous Repairs (Parts 4–5):**
   Provides three complementary mathematically sound replacements, each paired with explicit
   positive-step (`p = 1 > 0`) non-vacuity and sharpness witnesses:
   * **Explicit finite-path halting & volume-floor bounds** (`bohr_additive_path_corrected`,
     `bohr_additive_path_contradiction_corrected`, `m01_roth_finite_path_end_to_end_corrected`,
     `m01_roth_finite_path_volume_floor_corrected`, plus the multiplicative finite-path counterpart
     `bohr_mult_progress` / `bohr_multiplicative_path_corrected` noted in raw Part 3's header):
     deduce volume survival and density halting bounds along any explicit `T`-step trajectory with
     zero universal oracle premise.
   * **Bounded-density universal step oracle & ceiling-hit dichotomy** (`bohrBoundedAddOracle`,
     `m01_roth_build_trajectory_bounded_corrected`,
     `m01_roth_additive_bohr_bounded_hits_ceiling_corrected`): guard the universal oracle by the
     exact achievable additive ceiling `q * st.num + p * st.den ≤ q * st.den` (proved universally
     satisfiable for every `1 ≤ K`, `0 < q`, `V_min`, and `p` in `nonvacuity_bohrBoundedAddOracle`),
     and prove that dense initial states must exit above the ceiling at some round `t < T` while
     retaining volume `V_min ≤ (seq t).den`.
   * **Invariant-guarded (`P : BohrState → Prop`) multi-round halting engine**
     (`m01_roth_build_trajectory_invariant_corrected`,
     `m01_roth_additive_bohr_invariant_corrected`): restrict the step oracle to states satisfying an
     explicit invariant `P`, verified non-vacuous for `p = 1 > 0` via an exact-equality chain whose
     full-density endpoint drops below `V_min`.

Part 2 formalizes unconditional finite `Z/NZ` additive-energy inequalities; Parts 3–5 formalize
abstract natural-number volume and density recursion only. Despite raw Part 3's header mentioning
Roth/Bourgain and Kelley–Meka Bohr multi-round halting, the raw extract contained no multiplicative
theorem in code, and this module does **not** formalize Bohr sets, Fourier analysis, single-round
Roth/Bourgain/Kelley–Meka density increments on `Z/NZ`, or any asymptotic bound on `r_3(N)` or
`r_k(N)`.
-/

namespace Erdos142.M01ZRothBohrEndToEnd

/-! ### Part 1: Finite Sums, 1D CS & Odd-`N` Bijection -/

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

/-- **PART 1 PROOF-SUBCLAIM DEFECT REFUTATION (Raw `int_cs_1d` Branch Split):**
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

/-! ### Part 2: Exact Odd-`N` 3-AP-Free Additive-Energy Floor (`M01`) -/

def indZ (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0
def cardZ (N : Nat) (A : Nat → Bool) : Int := intFinSum (indZ A) N
def repSum (N : Nat) (A : Nat → Bool) (s : Nat) : Int :=
  intFinSum (fun x => indZ A x * indZ A ((s + (N - x % N)) % N)) N
def E_addZ (N : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun s => repSum N A s * repSum N A s) N
def T3_Z (N : Nat) (A : Nat → Bool) : Int :=
  intFinSum (fun y => indZ A y * repSum N A ((2 * y) % N)) N

/-- General odd-`N` physical-space 3-AP variance inequality on `Z/NZ` (unrestricted `A ⊆ Z/NZ`):
      `(N * T_3(A) - |A|^3)^2 ≤ |A| * (N - |A|) * (N * E_add(A) - |A|^4)`. -/
theorem m01_3ap_variance_oddN (N : Nat) (hodd : N % 2 = 1) (A : Nat → Bool) :
    ((N : Int) * T3_Z N A - cardZ N A * cardZ N A * cardZ N A) *
    ((N : Int) * T3_Z N A - cardZ N A * cardZ N A * cardZ N A) ≤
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
      ((N : Int) * T3_Z N A - α * α * α) * ((N : Int) * T3_Z N A - α * α * α) ≤
        α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)
  · exact hle
  · exfalso
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : α * ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) <
        ((N : Int) * T3_Z N A - α * α * α) * ((N : Int) * T3_Z N A - α * α * α)) hN2_pos
    omega

/-- **MAIN M01 THEOREM 1 (EXACT ODD-`N` 3-AP-FREE ADDITIVE-ENERGY FLOOR ON `Z/NZ` — VERIFIED VERBATIM)**:
    For EVERY odd `N` and EVERY 3-AP-free `A ⊆ Z/NZ` (so `T_3(A) = |A|`) with `0 < |A|`:
      `|A| * (|A|^2 - N)^2 <= (N - |A|) * (N * E_add(A) - |A|^4)`! -/
theorem m01_3ap_free_energy_floor_oddN (N : Nat) (hodd : N % 2 = 1) (A : Nat → Bool)
    (hpos : 0 < cardZ N A) (hfree : T3_Z N A = cardZ N A) :
    cardZ N A * (cardZ N A * cardZ N A - (N : Int)) * (cardZ N A * cardZ N A - (N : Int)) <=
      ((N : Int) - cardZ N A) * ((N : Int) * E_addZ N A - cardZ N A * cardZ N A * cardZ N A * cardZ N A) := by
  have hvar := m01_3ap_variance_oddN N hodd A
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
    have hαpos : 0 < α := hpos
    have hlt := Int.mul_lt_mul_of_pos_left
      (by omega : ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) <
        α * (α * α - (N : Int)) * (α * α - (N : Int))) hαpos
    omega

/-- Strict additive-energy excess corollary of `m01_3ap_free_energy_floor_oddN`:
    for any odd `N` and proper nonempty 3-AP-free `A ⊆ Z/NZ` with `|A|^2 ≠ N` (in particular
    every super-`√N` 3-AP-free subset), additive energy strictly exceeds the pseudorandom baseline
    `|A|^4 < N * E_add(A)`. -/
theorem m01_3ap_free_strict_energy_excess_oddN (N : Nat) (hodd : N % 2 = 1) (A : Nat → Bool)
    (hpos : 0 < cardZ N A) (hproper : cardZ N A < (N : Int))
    (hne : cardZ N A * cardZ N A ≠ (N : Int)) (hfree : T3_Z N A = cardZ N A) :
    cardZ N A * cardZ N A * cardZ N A * cardZ N A < (N : Int) * E_addZ N A := by
  have hfloor := m01_3ap_free_energy_floor_oddN N hodd A hpos hfree
  let α := cardZ N A
  let d := α * α - (N : Int)
  have hd_ne : d ≠ 0 := by
    dsimp only [d, α]
    omega
  have hd_sq_pos : 0 < d * d := by
    match Int.le_total 0 d with
    | Or.inl hd => exact Int.mul_pos (by omega) (by omega)
    | Or.inr hd =>
      have hnd : 0 < -d := by omega
      have h1 : 0 < (-d) * (-d) := Int.mul_pos hnd hnd
      have h2 : (-d) * (-d) = d * d := by grind
      omega
  have hlhs_pos : 0 < α * d * d := by
    have h1 : 0 < α * (d * d) := Int.mul_pos hpos hd_sq_pos
    have h2 : α * (d * d) = α * d * d := by grind
    omega
  have hrhs_pos : 0 < ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) := by
    change α * d * d ≤ ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) at hfloor
    omega
  by_cases hlt : α * α * α * α < (N : Int) * E_addZ N A
  · exact hlt
  · exfalso
    have hnonpos : ((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α) ≤ 0 := by
      have h1 : 0 ≤ (N : Int) - α := by
        dsimp only [α]
        omega
      have h2 : 0 ≤ -((N : Int) * E_addZ N A - α * α * α * α) := by omega
      have h3 : 0 ≤ ((N : Int) - α) * (-((N : Int) * E_addZ N A - α * α * α * α)) :=
        Int.mul_nonneg h1 h2
      have h4 : ((N : Int) - α) * (-((N : Int) * E_addZ N A - α * α * α * α)) =
                -(((N : Int) - α) * ((N : Int) * E_addZ N A - α * α * α * α)) := by grind
      omega
    omega

/-! ### Part 3: Original Bohr Multi-Round Halting (Preserved Verbatim) & Formal Defect Refutation -/

structure BohrState where
  num  : Nat
  den  : Nat
  hpos : 0 < den
  hle  : num <= den

theorem bohr_vol_survival (vol : Nat → Nat) (K : Nat) :
    ∀ t, (∀ s, s < t → vol s <= vol (s + 1) * K) → vol 0 <= vol t * K ^ t
  | 0, _ => by simp
  | t + 1, hstep => by
    have ih := bohr_vol_survival vol K t (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have h1 := Nat.mul_le_mul_right (K ^ t) hst
    have hp : vol (t + 1) * K * K ^ t = vol (t + 1) * K ^ (t + 1) := by
      rw [Nat.pow_succ]
      grind
    rw [hp] at h1
    exact Nat.le_trans ih h1

theorem bohr_add_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s <= t → 0 < den s) →
      (∀ s, s < t → q * num s * den (s + 1) + p * den s * den (s + 1) <= q * num (s + 1) * den s) →
      q * num 0 * den t + t * p * den 0 * den t <= q * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := bohr_add_progress num den p q t
      (fun s hs => hpos s (by omega)) (fun s hs => hstep s (by omega))
    have hst := hstep t (Nat.lt_succ_self t)
    have hdt : 0 < den t := hpos t (by omega)
    have h1 := Nat.mul_le_mul_right (den (t + 1)) ih
    have h2 := Nat.mul_le_mul_right (den 0) hst
    have hcomb : (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t <=
                 (q * num (t + 1) * den 0) * den t := by
      have e1 : (q * num 0 * den t + t * p * den 0 * den t) * den (t + 1) + p * den 0 * den (t + 1) * den t =
                (q * num 0 * den (t + 1) + (t + 1) * p * den 0 * den (t + 1)) * den t := by grind
      have e2 : (q * num t * den 0) * den (t + 1) + p * den 0 * den (t + 1) * den t =
                (q * num t * den (t + 1) + p * den t * den (t + 1)) * den 0 := by grind
      have e3 : q * num (t + 1) * den t * den 0 = (q * num (t + 1) * den 0) * den t := by grind
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hdt

/-- Single-round multiplicative volume survival inequality `st.den ≤ st'.den * K`. -/
def bohrVolStep (K : Nat) (st st' : BohrState) : Prop :=
  st.den ≤ st'.den * K

/-- Rational-free single-round additive density increment by `+ p / q`. -/
def bohrAddStep (p q : Nat) (st st' : BohrState) : Prop :=
  q * st.num * st'.den + p * st.den * st'.den ≤ q * st'.num * st.den

/-- Rational-free single-round multiplicative density increment by factor `(q + p) / q`. -/
def bohrMultStep (p q : Nat) (st st' : BohrState) : Prop :=
  (q + p) * st.num * st'.den ≤ q * st'.num * st.den

/-- Unguarded universal additive step oracle of raw `m01_roth_additive_bohr_end_to_end`.
    **DEFECT:** Impossible for every `0 < p` (see `defect_bohrAddOracle_refuted`). -/
def bohrAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : BohrState, V_min ≤ st.den →
    ∃ st' : BohrState, bohrVolStep K st st' ∧ bohrAddStep p q st st'

/-- Unguarded universal multiplicative step oracle counterpart (for Kelley–Meka multiplicative
    Bohr halting mentioned in raw Part 3's header).
    **DEFECT:** Impossible for every `0 < p` (see `defect_bohrMultOracle_refuted`). -/
def bohrMultOracle (K V_min p q : Nat) : Prop :=
  ∀ st : BohrState, V_min ≤ st.den →
    ∃ st' : BohrState, bohrVolStep K st st' ∧ bohrMultStep p q st st'

/-- Original additive Bohr multi-round halting implication preserved verbatim from raw Part 3.
    **AUDIT WARNING (VACUOUS FOR `0 < p`, TRIVIAL FOR `p = 0`):** The universal `stepOracle`
    premise quantifies over ALL `st : BohrState` with `V_min ≤ st.den`, including full-density
    states such as `⟨V_min + 1, V_min + 1, _, _⟩`, which forces `p = 0`
    (`defect_raw_stepOracle_refuted`, `defect_bohrAddOracle_iff_p_eq_zero`). Hence this
    implication is vacuously true for every positive additive density increment `0 < p` and
    degenerates at `p = 0` to `q * init.num ≤ q * init.den`
    (`defect_p_eq_zero_conclusion_trivial`). See Part 4 for non-vacuous replacements. -/
theorem m01_roth_additive_bohr_end_to_end (K V_min p q T : Nat) (hK : 1 <= K)
    (init : BohrState) (hvol : V_min * K ^ T <= init.den)
    (stepOracle : ∀ st : BohrState, V_min <= st.den →
      ∃ st' : BohrState, st.den <= st'.den * K ∧ q * st.num * st'.den + p * st.den * st'.den <= q * st'.num * st.den) :
    q * init.num + T * p * init.den <= q * init.den := by
  have hbuild : ∀ t, V_min * K ^ t <= init.den →
      ∃ seq : Nat → BohrState, seq 0 = init ∧
        (∀ s, s < t → (seq s).den <= (seq (s + 1)).den * K) ∧
        (∀ s, s < t → q * (seq s).num * (seq (s + 1)).den + p * (seq s).den * (seq (s + 1)).den <= q * (seq (s + 1)).num * (seq s).den) := by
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
        have hsurv := bohr_vol_survival (fun s => (seq s).den) K k hret
        rw [hseq0] at hsurv
        have hroom : V_min <= (seq k).den :=
          Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) (Nat.pow_pos (by omega))
        match stepOracle (seq k) hroom with
        | ⟨st_next, hnv, hni⟩ =>
          let seq' : Nat → BohrState := fun s => if s <= k then seq s else st_next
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
    have hprog := bohr_add_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
      (fun s _ => (seq s).hpos) hinc
    have htop : q * (seq T).num * (seq 0).den <= (q * (seq 0).den) * (seq T).den := by
      have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
      have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
      rw [hr] at h1
      exact h1
    have hfact : (q * (seq 0).num + T * p * (seq 0).den) * (seq T).den =
        q * (seq 0).num * (seq T).den + T * p * (seq 0).den * (seq T).den := by
      grind
    rw [← hfact] at hprog
    have hres := Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
    rw [hseq0] at hres
    exact hres

/-! #### Formal Defect Refutations for the Raw Universal Step Oracle -/

/-- **DEFECT OBSTRUCTION 1 (Sharp Additive Ceiling):**
    Any valid additive increment step `st → st'` between `BohrState`s forces
    `q * st.num + p * st.den ≤ q * st.den`. Equivalently, NO state whose density strictly exceeds
    `1 - p / q` (in particular, NO full-density state `num = den` when `0 < p`) can have an
    additive successor. -/
theorem defect_above_ceiling_no_add_step (p q : Nat) (st st' : BohrState)
    (hstep : bohrAddStep p q st st') :
    q * st.num + p * st.den ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  have hfact : (q * st.num + p * st.den) * st'.den =
      q * st.num * st'.den + p * st.den * st'.den := by
    grind
  have hle : (q * st.num + p * st.den) * st'.den ≤ (q * st.den) * st'.den := by
    rw [hfact]
    exact Nat.le_trans hstep h1
  exact Nat.le_of_mul_le_mul_right hle st'.hpos

/-- **DEFECT OBSTRUCTION 2 (Full-Density Additive Step Forces `p = 0`):**
    From any full-density `BohrState` (`st.num = st.den`), any additive increment step forces
    `p = 0`. -/
theorem defect_full_density_add_forces_p_zero (p q : Nat) (st st' : BohrState)
    (hfull : st.num = st.den) (hstep : bohrAddStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_add_step p q st st' hstep
  rw [hfull] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT OBSTRUCTION 3 (Unconditional Universal Additive Oracle Collapse):**
    Even without assuming `1 ≤ K`, the universal additive step oracle `bohrAddOracle K V_min p q`
    forces `p = 0` via the full-density state `⟨V_min + 1, V_min + 1, _, _⟩`. -/
theorem defect_bohrAddOracle_forces_p_zero (K V_min p q : Nat)
    (horacle : bohrAddOracle K V_min p q) :
    p = 0 := by
  let stFull : BohrState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hadd⟩
  exact defect_full_density_add_forces_p_zero p q stFull st' rfl hadd

/-- **DEFECT CHARACTERIZATION 1 (Exact Universal Additive Oracle Equivalence):**
    For all `K, V_min, p, q : Nat` with `1 ≤ K`, the universal additive oracle `bohrAddOracle`
    of raw M086 holds if and only if `p = 0` (zero density increment). -/
theorem defect_bohrAddOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    bohrAddOracle K V_min p q ↔ p = 0 := by
  constructor
  · exact defect_bohrAddOracle_forces_p_zero K V_min p q
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    refine ⟨st, hvol, ?_⟩
    simp [bohrAddStep, hp]

/-- **FORMAL DEFECT REFUTATION 1 (Universal Additive Oracle Refuted for Every `0 < p`):**
    Unconditionally false for ALL `K, V_min, q : Nat` whenever `0 < p`. -/
theorem defect_bohrAddOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ bohrAddOracle K V_min p q := by
  intro horacle
  have h0 : p = 0 := defect_bohrAddOracle_forces_p_zero K V_min p q horacle
  omega

/-- **FORMAL DEFECT REFUTATION 2 (Exact Literal `stepOracle` Premise of Raw Part 3 Refuted):**
    For every `K, V_min, p, q : Nat` with `0 < p`, the exact literal `stepOracle` premise of raw
    `m01_roth_additive_bohr_end_to_end` is false. -/
theorem defect_raw_stepOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ (∀ st : BohrState, V_min <= st.den →
      ∃ st' : BohrState,
        st.den <= st'.den * K ∧
        q * st.num * st'.den + p * st.den * st'.den <= q * st'.num * st.den) :=
  defect_bohrAddOracle_refuted K V_min p q hp

/-- **DEFECT COMPLETENESS (The Unique Satisfiable Case `p = 0` Is Trivial):**
    Together with `defect_raw_stepOracle_refuted`, this shows that raw
    `m01_roth_additive_bohr_end_to_end` is vacuous for every `0 < p` and collapses at `p = 0` to
    an unconditional consequence of `init.hle` requiring neither `stepOracle` nor `hvol`. -/
theorem defect_p_eq_zero_conclusion_trivial (q T : Nat) (init : BohrState) :
    q * init.num + T * 0 * init.den ≤ q * init.den := by
  simpa using Nat.mul_le_mul_left q init.hle

/-- **DEFECT OBSTRUCTION 4 (Sharp Multiplicative Ceiling):**
    Any valid multiplicative increment step `st → st'` between `BohrState`s forces
    `(q + p) * st.num ≤ q * st.den`. -/
theorem defect_above_ceiling_no_mult_step (p q : Nat) (st st' : BohrState)
    (hstep : bohrMultStep p q st st') :
    (q + p) * st.num ≤ q * st.den := by
  have h1 : q * st'.num * st.den ≤ (q * st.den) * st'.den := by
    have hmul := Nat.mul_le_mul_right st.den (Nat.mul_le_mul_left q st'.hle)
    have hr : q * st'.den * st.den = (q * st.den) * st'.den := by grind
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep h1) st'.hpos

/-- **DEFECT OBSTRUCTION 5 (Full-Density Multiplicative Step Forces `p = 0`):** -/
theorem defect_full_density_mult_forces_p_zero (p q : Nat) (st st' : BohrState)
    (hfull : st.num = st.den) (hstep : bohrMultStep p q st st') :
    p = 0 := by
  have hceil := defect_above_ceiling_no_mult_step p q st st' hstep
  rw [hfull, Nat.add_mul] at hceil
  have hp0 : p * st.den = 0 := by omega
  by_cases hp : p = 0
  · exact hp
  · have hpos : 0 < p * st.den := Nat.mul_pos (by omega) st.hpos
    omega

/-- **DEFECT CHARACTERIZATION 2 (Universal Multiplicative Oracle Equivalence):**
    For `1 ≤ K`, the universal multiplicative oracle `bohrMultOracle` holds iff `p = 0`. -/
theorem defect_bohrMultOracle_iff_p_eq_zero (K V_min p q : Nat) (hK : 1 ≤ K) :
    bohrMultOracle K V_min p q ↔ p = 0 := by
  constructor
  · intro horacle
    let stFull : BohrState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
    rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
    exact defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
  · intro hp st _
    have hvol : st.den ≤ st.den * K := by
      simpa using Nat.mul_le_mul_left st.den hK
    exact ⟨st, hvol, by simp [bohrMultStep, hp]⟩

/-- **FORMAL DEFECT REFUTATION 3 (Universal Multiplicative Oracle Refuted for Every `0 < p`):** -/
theorem defect_bohrMultOracle_refuted (K V_min p q : Nat) (hp : 0 < p) :
    ¬ bohrMultOracle K V_min p q := by
  intro horacle
  let stFull : BohrState := ⟨V_min + 1, V_min + 1, Nat.succ_pos V_min, Nat.le_refl _⟩
  rcases horacle stFull (Nat.le_succ V_min) with ⟨st', _, hmult⟩
  have h0 : p = 0 := defect_full_density_mult_forces_p_zero p q stFull st' rfl hmult
  omega

/-- **COMBINED UNIVERSAL-ORACLE REFUTATION:**
    For every `0 < p`, NEITHER a universal additive nor a universal multiplicative density-increment
    oracle over `BohrState` exists at any volume threshold `V_min` and loss factor `K`. -/
theorem defect_no_universal_add_or_mult_oracle (K V_min p q : Nat) (hp : 0 < p) :
    ¬ bohrAddOracle K V_min p q ∧ ¬ bohrMultOracle K V_min p q :=
  ⟨defect_bohrAddOracle_refuted K V_min p q hp, defect_bohrMultOracle_refuted K V_min p q hp⟩

/-! ### Part 4: Honestly Repaired Multi-Round Theorems (Finite-Path, Bounded-Density & Invariant-Guarded) -/

/-! #### Repair A: Explicit Finite-Path Halting & Volume-Floor Bounds (Zero Universal Oracle) -/

/-- **CORRECTED THEOREM A1 (Pure Finite-Path Additive Density Halting):**
    Any explicit `T`-step additive density-increment path `seq : Nat → BohrState` obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and `T * p ≤ q`, with zero
    universal oracle premise. -/
theorem bohr_additive_path_corrected (p q T : Nat) (seq : Nat → BohrState)
    (hadd : ∀ s, s < T → bohrAddStep p q (seq s) (seq (s + 1))) :
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧ T * p ≤ q := by
  have hprog := bohr_add_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hadd
  have htop : q * (seq T).num * (seq 0).den ≤ (q * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left q (seq T).hle)
    have hr : q * (seq T).den * (seq 0).den = (q * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  have hfact : (q * (seq 0).num + T * p * (seq 0).den) * (seq T).den =
      q * (seq 0).num * (seq T).den + T * p * (seq 0).den * (seq T).den := by
    grind
  rw [← hfact] at hprog
  have h1 : q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos
  have h2 : (T * p) * (seq 0).den ≤ q * (seq 0).den := by omega
  exact ⟨h1, Nat.le_of_mul_le_mul_right h2 (seq 0).hpos⟩

/-- **CORRECTED THEOREM A2 (Finite-Path Halting Contradiction Beyond `q < T * p`):**
    Whenever `q * init.den < q * init.num + T * p * init.den` (in particular whenever `q < T * p`),
    NO explicit `T`-step additive density-increment trajectory starting at `init` can exist. -/
theorem bohr_additive_path_contradiction_corrected (p q T : Nat) (init : BohrState)
    (hexceed : q * init.den < q * init.num + T * p * init.den) :
    ¬ ∃ seq : Nat → BohrState,
        seq 0 = init ∧ ∀ s, s < T → bohrAddStep p q (seq s) (seq (s + 1)) := by
  rintro ⟨seq, hseq0, hadd⟩
  have hhalt := (bohr_additive_path_corrected p q T seq hadd).1
  rw [hseq0] at hhalt
  omega

/-- **CORRECTED THEOREM A3 (Coupled Finite-Path Volume-Survival & Additive Halting):**
    For any explicit `T`-step trajectory satisfying per-round multiplicative volume survival
    `bohrVolStep K` and additive density increment `bohrAddStep p q`, every round `s ≤ T`
    satisfies `(seq 0).den ≤ (seq s).den * K ^ s`, AND the initial density obeys
    `q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den` and `T * p ≤ q`. -/
theorem m01_roth_finite_path_end_to_end_corrected (K p q T : Nat) (seq : Nat → BohrState)
    (hvol : ∀ s, s < T → bohrVolStep K (seq s) (seq (s + 1)))
    (hadd : ∀ s, s < T → bohrAddStep p q (seq s) (seq (s + 1))) :
    (∀ s, s ≤ T → (seq 0).den ≤ (seq s).den * K ^ s) ∧
    q * (seq 0).num + T * p * (seq 0).den ≤ q * (seq 0).den ∧
    T * p ≤ q := by
  have hhalt := bohr_additive_path_corrected p q T seq hadd
  refine ⟨?_, hhalt.1, hhalt.2⟩
  intro s hs
  exact bohr_vol_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))

/-- **CORRECTED THEOREM A4 (Finite-Path Volume-Floor Preservation):**
    Along any explicit `T`-step trajectory satisfying `bohrVolStep K` with `1 ≤ K` and initial
    volume budget `V_min * K ^ T ≤ (seq 0).den`, every round `s ≤ T` remains above the volume
    threshold `V_min ≤ (seq s).den`. -/
theorem m01_roth_finite_path_volume_floor_corrected (K V_min T : Nat) (hK : 1 ≤ K)
    (seq : Nat → BohrState)
    (hbudget : V_min * K ^ T ≤ (seq 0).den)
    (hvol : ∀ s, s < T → bohrVolStep K (seq s) (seq (s + 1))) :
    ∀ s, s ≤ T → V_min ≤ (seq s).den := by
  intro s hs
  have hsurv := bohr_vol_survival (fun k => (seq k).den) K s (fun k hk => hvol k (by omega))
  have hpow_le : K ^ s ≤ K ^ T := Nat.pow_le_pow_right (by omega) hs
  have hprev : V_min * K ^ s ≤ (seq 0).den :=
    Nat.le_trans (Nat.mul_le_mul_left V_min hpow_le) hbudget
  have hpos : 0 < K ^ s := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hpos

/-- Multiplicative density progress recurrence (companion to `bohr_add_progress`, completing
    the multiplicative finite-path case noted in raw Part 3's header). -/
theorem bohr_mult_progress (num den : Nat → Nat) (p q : Nat) :
    ∀ t, (∀ s, s ≤ t → 0 < den s) →
      (∀ s, s < t → (q + p) * num s * den (s + 1) ≤ q * num (s + 1) * den s) →
      (q + p) ^ t * num 0 * den t ≤ q ^ t * num t * den 0
  | 0, _, _ => by simp
  | t + 1, hpos, hstep => by
    have ih := bohr_mult_progress num den p q t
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

/-- **CORRECTED THEOREM A5 (Pure Finite-Path Multiplicative Density Halting):**
    Any explicit `T`-step multiplicative density-increment path `seq : Nat → BohrState` obeys
    `(q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den`, with zero universal oracle premise. -/
theorem bohr_multiplicative_path_corrected (p q T : Nat) (seq : Nat → BohrState)
    (hmult : ∀ s, s < T → bohrMultStep p q (seq s) (seq (s + 1))) :
    (q + p) ^ T * (seq 0).num ≤ q ^ T * (seq 0).den := by
  have hprog := bohr_mult_progress (fun s => (seq s).num) (fun s => (seq s).den) p q T
    (fun s _ => (seq s).hpos) hmult
  have htop : q ^ T * (seq T).num * (seq 0).den ≤ (q ^ T * (seq 0).den) * (seq T).den := by
    have h1 := Nat.mul_le_mul_right (seq 0).den (Nat.mul_le_mul_left (q ^ T) (seq T).hle)
    have hr : q ^ T * (seq T).den * (seq 0).den = (q ^ T * (seq 0).den) * (seq T).den := by grind
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hprog htop) (seq T).hpos

/-! #### Repair B: Bounded-Density Universal Step Oracle & High-Density Ceiling-Hit Dichotomy -/

/-- Bounded-density additive step oracle: requires an additive jump `+ p / q` only on states
    with volume room `V_min ≤ st.den` AND below the exact achievable additive density ceiling
    `q * st.num + p * st.den ≤ q * st.den`. Satisfiable for every `1 ≤ K`, `0 < q`, `V_min`, and `p`
    (see `nonvacuity_bohrBoundedAddOracle`). -/
def bohrBoundedAddOracle (K V_min p q : Nat) : Prop :=
  ∀ st : BohrState,
    V_min ≤ st.den →
    q * st.num + p * st.den ≤ q * st.den →
    ∃ st' : BohrState, bohrVolStep K st st' ∧ bohrAddStep p q st st'

/-- **CORRECTED THEOREM B1 (Bounded-Density Additive Trajectory Dichotomy):**
    Given `1 ≤ K`, a `bohrBoundedAddOracle K V_min p q`, and initial volume `V_min * K ^ T ≤ init.den`,
    EITHER:
    (1) a full `T`-step additive trajectory from `init` exists (hence
        `q * init.num + T * p * init.den ≤ q * init.den`),
    OR
    (2) at some round `t < T`, a `t`-step trajectory reaches a state `seq t` still satisfying
        `V_min ≤ (seq t).den` whose density strictly exceeds the additive ceiling `1 - p / q`
        (`q * (seq t).den < q * (seq t).num + p * (seq t).den`). -/
theorem m01_roth_build_trajectory_bounded_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (init : BohrState) (oracle : bohrBoundedAddOracle K V_min p q) :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      (∃ seq : Nat → BohrState,
        seq 0 = init ∧
        (∀ s, s < T → bohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → bohrAddStep p q (seq s) (seq (s + 1)))) ∨
      (∃ t, t < T ∧ ∃ seq : Nat → BohrState,
        seq 0 = init ∧
        (∀ s, s < t → bohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < t → bohrAddStep p q (seq s) (seq (s + 1))) ∧
        V_min ≤ (seq t).den ∧
        q * (seq t).den < q * (seq t).num + p * (seq t).den)
  | 0, _ =>
    Or.inl ⟨fun _ => init, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases m01_roth_build_trajectory_bounded_corrected K V_min p q hK init oracle T hprev with
      ⟨seq, hseq0, hret, hadd⟩ | ⟨t, ht, seq, hseq0, hret, hadd, hroom, hhi⟩
    · have hsurv := bohr_vol_survival (fun s => (seq s).den) K T hret
      rw [hseq0] at hsurv
      have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
      have hroom : V_min ≤ (seq T).den :=
        Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
      by_cases hcap : q * (seq T).num + p * (seq T).den ≤ q * (seq T).den
      · rcases oracle (seq T) hroom hcap with ⟨st_next, hnext_vol, hnext_add⟩
        let seq' : Nat → BohrState := fun s => if s ≤ T then seq s else st_next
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

/-- **CORRECTED THEOREM B2 (Bounded-Density High-Density Ceiling Exit):**
    If `init` satisfies `q * init.den < q * init.num + T * p * init.den` (in particular whenever
    `q < T * p`) and `V_min * K ^ T ≤ init.den` with `1 ≤ K`, then any `bohrBoundedAddOracle`
    MUST produce a state `seq t` at some round `t < T` with `V_min ≤ (seq t).den` whose density
    strictly exceeds the additive ceiling `1 - p / q`. -/
theorem m01_roth_additive_bohr_bounded_hits_ceiling_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (init : BohrState) (hvol : V_min * K ^ T ≤ init.den)
    (oracle : bohrBoundedAddOracle K V_min p q)
    (hdense : q * init.den < q * init.num + T * p * init.den) :
    ∃ t, t < T ∧ ∃ seq : Nat → BohrState,
      seq 0 = init ∧
      (∀ s, s < t → bohrVolStep K (seq s) (seq (s + 1))) ∧
      (∀ s, s < t → bohrAddStep p q (seq s) (seq (s + 1))) ∧
      V_min ≤ (seq t).den ∧
      q * (seq t).den < q * (seq t).num + p * (seq t).den := by
  rcases m01_roth_build_trajectory_bounded_corrected K V_min p q hK init oracle T hvol with
    ⟨seq, hseq0, _, hadd⟩ | hhit
  · exfalso
    have hhalt := (bohr_additive_path_corrected p q T seq hadd).1
    rw [hseq0] at hhalt
    omega
  · exact hhit

/-! #### Repair C: Invariant-Guarded (`P : BohrState → Prop`) Multi-Round Halting Engine -/

/-- **CORRECTED THEOREM C1 (Invariant-Guarded Trajectory Builder):**
    Restricting the step oracle to states satisfying an explicit invariant `P : BohrState → Prop`
    (modeling e.g. 3-AP-free subsets on structured ambient sets) removes the full-density
    contradiction of the raw universal oracle while preserving multi-round trajectory
    construction whenever `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem m01_roth_build_trajectory_invariant_corrected (K V_min p q : Nat) (hK : 1 ≤ K)
    (P : BohrState → Prop) (init : BohrState) (hinitP : P init)
    (stepOracleP : ∀ st : BohrState,
      P st →
      V_min ≤ st.den →
      ∃ st' : BohrState, P st' ∧ bohrVolStep K st st' ∧ bohrAddStep p q st st') :
    ∀ T,
      V_min * K ^ T ≤ init.den →
      ∃ seq : Nat → BohrState,
        seq 0 = init ∧
        (∀ s, s ≤ T → P (seq s)) ∧
        (∀ s, s < T → bohrVolStep K (seq s) (seq (s + 1))) ∧
        (∀ s, s < T → bohrAddStep p q (seq s) (seq (s + 1)))
  | 0, _ =>
    ⟨fun _ => init, rfl,
      fun _ _ => hinitP,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, hvol => by
    have hKt : K ^ T ≤ K ^ (T + 1) := by
      rw [Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left (K ^ T) hK
      simp only [Nat.mul_one] at hmul
      exact hmul
    have hprev : V_min * K ^ T ≤ init.den :=
      Nat.le_trans (Nat.mul_le_mul_left V_min hKt) hvol
    rcases m01_roth_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
      stepOracleP T hprev with ⟨seq, hseq0, hP, hret, hadd⟩
    have hsurv := bohr_vol_survival (fun s => (seq s).den) K T hret
    rw [hseq0] at hsurv
    have hKt_pos : 0 < K ^ T := Nat.pow_pos (by omega)
    have hroom : V_min ≤ (seq T).den :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans hprev hsurv) hKt_pos
    rcases stepOracleP (seq T) (hP T (Nat.le_refl T)) hroom with
      ⟨st_next, hnextP, hnext_vol, hnext_add⟩
    let seq' : Nat → BohrState := fun s => if s ≤ T then seq s else st_next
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
        exact hadd s hlt
      · have heq : s = T := by omega
        subst heq
        simp [seq', Nat.not_succ_le_self]
        exact hnext_add

/-- **CORRECTED THEOREM C2 (Invariant-Guarded Additive Multi-Round Halting):**
    Drop-in non-vacuous replacement for raw `m01_roth_additive_bohr_end_to_end`:
    for any invariant `P` satisfied by `init` and preserved by `stepOracleP`, whenever `1 ≤ K`
    and `V_min * K ^ T ≤ init.den`, we have
    `q * init.num + T * p * init.den ≤ q * init.den ∧ T * p ≤ q`. -/
theorem m01_roth_additive_bohr_invariant_corrected (K V_min p q T : Nat) (hK : 1 ≤ K)
    (P : BohrState → Prop) (init : BohrState) (hinitP : P init)
    (hvol : V_min * K ^ T ≤ init.den)
    (stepOracleP : ∀ st : BohrState,
      P st →
      V_min ≤ st.den →
      ∃ st' : BohrState, P st' ∧ bohrVolStep K st st' ∧ bohrAddStep p q st st') :
    q * init.num + T * p * init.den ≤ q * init.den ∧ T * p ≤ q := by
  rcases m01_roth_build_trajectory_invariant_corrected K V_min p q hK P init hinitP
    stepOracleP T hvol with ⟨seq, hseq0, _, _, hadd⟩
  have hhalt := bohr_additive_path_corrected p q T seq hadd
  rw [hseq0] at hhalt
  exact hhalt

/-! ### Part 5: Non-Vacuity & Sharpness Witnesses -/

/-- Exact-equality sharpness witness for `m01_3ap_free_energy_floor_oddN` on `Z/3Z`:
    `A = {0, 1}` is nonempty, 3-AP-free (`T3_Z 3 A = 2 = |A|`), has `E_addZ 3 A = 6`, and attains
    EXACT EQUALITY `LHS = 2 * (4 - 3)^2 = 2 = (3 - 2) * (3 * 6 - 16) = RHS`. -/
theorem nonvacuity_m01_3ap_free_energy_floor_sharp_Z3 :
    let A : Nat → Bool := fun x => x == 0 || x == 1
    3 % 2 = 1 ∧
    0 < cardZ 3 A ∧
    cardZ 3 A = 2 ∧
    T3_Z 3 A = cardZ 3 A ∧
    E_addZ 3 A = 6 ∧
    cardZ 3 A * (cardZ 3 A * cardZ 3 A - (3 : Int)) * (cardZ 3 A * cardZ 3 A - (3 : Int)) =
      ((3 : Int) - cardZ 3 A) *
        ((3 : Int) * E_addZ 3 A - cardZ 3 A * cardZ 3 A * cardZ 3 A * cardZ 3 A) := by
  decide

/-- Concrete super-`√N` 3-AP-free witness on `Z/7Z` (`A = {0, 1, 3}`, `|A| = 3 > √7`) exercising
    `m01_3ap_free_energy_floor_oddN` and `m01_3ap_free_strict_energy_excess_oddN` with
    `LHS = 12 < 96 = RHS` and strict additive energy excess `7 * E_add(A) - |A|^4 = 24 > 0`. -/
theorem nonvacuity_m01_3ap_free_energy_floor_Z7 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3
    7 % 2 = 1 ∧
    cardZ 7 A = 3 ∧
    T3_Z 7 A = 3 ∧
    E_addZ 7 A = 15 ∧
    cardZ 7 A * (cardZ 7 A * cardZ 7 A - (7 : Int)) * (cardZ 7 A * cardZ 7 A - (7 : Int)) = 12 ∧
    ((7 : Int) - cardZ 7 A) *
      ((7 : Int) * E_addZ 7 A - cardZ 7 A * cardZ 7 A * cardZ 7 A * cardZ 7 A) = 96 ∧
    (7 : Int) * E_addZ 7 A - cardZ 7 A * cardZ 7 A * cardZ 7 A * cardZ 7 A = 24 := by
  decide

/-- Concrete 3-step exact-equality positive-increment finite-path witness
    (`4/16 → 4/8 → 3/4 → 2/2`, `K = 2, V_min = 2, p = 1, q = 4, T = 3`): attains exact equality
    at every volume step, every `+ 1/4` additive density step, the volume budget `2 * 2^3 = 16`,
    and the halting bound `4 * 4 + 3 * 1 * 16 = 64 = 4 * 16`. -/
theorem nonvacuity_m01_finite_path_add_sharp :
    ∃ seq : Nat → BohrState,
      (seq 0).num = 4 ∧ (seq 0).den = 16 ∧
      2 * 2 ^ 3 ≤ (seq 0).den ∧
      (∀ s, s < 3 → bohrVolStep 2 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 3 → bohrAddStep 1 4 (seq s) (seq (s + 1))) ∧
      4 * (seq 0).num + 3 * 1 * (seq 0).den = 4 * (seq 0).den := by
  let s0 : BohrState := ⟨4, 16, by decide, by decide⟩
  let s1 : BohrState := ⟨4, 8, by decide, by decide⟩
  let s2 : BohrState := ⟨3, 4, by decide, by decide⟩
  let s3 : BohrState := ⟨2, 2, by decide, by decide⟩
  let seq : Nat → BohrState :=
    fun s => if s = 0 then s0 else if s = 1 then s1 else if s = 2 then s2 else s3
  refine ⟨seq, rfl, rfl, by decide, ?_, ?_, by decide⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [seq, s0, s1, s2, s3, bohrVolStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [seq, s0, s1, s2, s3, bohrAddStep]

/-- Concrete 2-step joint additive (`+ 1/4`) and multiplicative (`× 2`) finite-path witness
    (`1/4 → 2/4 → 4/4`) ending at full density, matching `DensitySteps.attainable_steps`. -/
theorem nonvacuity_bohr_attainable_add_and_mult_steps :
    ∃ seq : Nat → BohrState,
      (seq 0).num = 1 ∧ (seq 0).den = 4 ∧
      (∀ s, s < 2 → bohrAddStep 1 4 (seq s) (seq (s + 1))) ∧
      (∀ s, s < 2 → bohrMultStep 1 1 (seq s) (seq (s + 1))) := by
  let s0 : BohrState := ⟨1, 4, by decide, by decide⟩
  let s1 : BohrState := ⟨2, 4, by decide, by decide⟩
  let s2 : BohrState := ⟨4, 4, by decide, by decide⟩
  let seq : Nat → BohrState := fun s => if s = 0 then s0 else if s = 1 then s1 else s2
  refine ⟨seq, rfl, rfl, ?_, ?_⟩
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, bohrAddStep]
  · intro s hs
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [seq, s0, s1, s2, bohrMultStep]

/-- Universal non-vacuity of `bohrBoundedAddOracle`: satisfiable for ALL parameters with `1 ≤ K`
    and `0 < q`, including arbitrarily large positive additive increments `p > 0` (in sharp
    contrast to raw `bohrAddOracle`, which is refuted for every `0 < p`). -/
theorem nonvacuity_bohrBoundedAddOracle (K V_min p q : Nat) (hK : 1 ≤ K) (hq : 0 < q) :
    bohrBoundedAddOracle K V_min p q := by
  intro st _ hcap
  let st' : BohrState := ⟨q * st.num + p * st.den, q * st.den, Nat.mul_pos hq st.hpos, hcap⟩
  refine ⟨st', ?_, ?_⟩
  · dsimp only [st', bohrVolStep]
    have h1 : 1 ≤ q * K := Nat.mul_pos hq (by omega)
    have h2 : st.den ≤ st.den * (q * K) := by
      simpa using Nat.mul_le_mul_left st.den h1
    have h3 : st.den * (q * K) = q * st.den * K := by grind
    rw [h3] at h2
    exact h2
  · change q * st.num * (q * st.den) + p * st.den * (q * st.den) ≤
      q * (q * st.num + p * st.den) * st.den
    have heq : q * st.num * (q * st.den) + p * st.den * (q * st.den) =
        q * (q * st.num + p * st.den) * st.den := by
      grind
    exact Nat.le_of_eq heq

/-- Concrete non-vacuity witness for `m01_roth_additive_bohr_bounded_hits_ceiling_corrected`
    with `K = 2, V_min = 4, p = 1, q = 4, T = 2` and initial density `12/16 = 3/4 > 1 - 2/4`. -/
theorem nonvacuity_m01_roth_bounded_hits_ceiling :
    ∃ init : BohrState,
      4 * 2 ^ 2 ≤ init.den ∧
      bohrBoundedAddOracle 2 4 1 4 ∧
      4 * init.den < 4 * init.num + 2 * 1 * init.den := by
  let init : BohrState := ⟨12, 16, by decide, by decide⟩
  exact ⟨init, by decide,
    nonvacuity_bohrBoundedAddOracle 2 4 1 4 (by decide) (by decide),
    by simp [init]⟩

/-- Concrete non-vacuity witness for `m01_roth_additive_bohr_invariant_corrected` with positive
    additive increment `p = 1 > 0` (`K = 2, V_min = 4, q = 4, T = 2`):
    the 4-state chain `4/16 → 4/8 → 3/4 → 2/2` drops below `V_min = 4` at its full-density
    endpoint (`den = 2 < 4`), making the positive-step `P`-oracle jointly satisfiable with
    `P init` and `V_min * K ^ T ≤ init.den`. -/
theorem nonvacuity_m01_roth_invariant_corrected :
    ∃ (P : BohrState → Prop) (init : BohrState),
      P init ∧
      4 * 2 ^ 2 ≤ init.den ∧
      (∀ st : BohrState, P st → 4 ≤ st.den →
        ∃ st' : BohrState, P st' ∧ bohrVolStep 2 st st' ∧ bohrAddStep 1 4 st st') := by
  let s0 : BohrState := ⟨4, 16, by decide, by decide⟩
  let s1 : BohrState := ⟨4, 8, by decide, by decide⟩
  let s2 : BohrState := ⟨3, 4, by decide, by decide⟩
  let s3 : BohrState := ⟨2, 2, by decide, by decide⟩
  let P : BohrState → Prop := fun st => st = s0 ∨ st = s1 ∨ st = s2 ∨ st = s3
  refine ⟨P, s0, Or.inl rfl, by decide, ?_⟩
  intro st hP hroom
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨s1, Or.inr (Or.inl rfl), by simp [s0, s1, bohrVolStep], by simp [s0, s1, bohrAddStep]⟩
  · exact ⟨s2, Or.inr (Or.inr (Or.inl rfl)), by simp [s1, s2, bohrVolStep], by simp [s1, s2, bohrAddStep]⟩
  · exact ⟨s3, Or.inr (Or.inr (Or.inr rfl)), by simp [s2, s3, bohrVolStep], by simp [s2, s3, bohrAddStep]⟩
  · exfalso
    simp [s3] at hroom

end Erdos142.M01ZRothBohrEndToEnd
