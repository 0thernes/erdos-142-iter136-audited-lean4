set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M097 — Exact Integer Rényi-2 Support Compression, `L^{2^m}` Moment Ladder, `L^p` Averaging, and Multiplicative Codimension-Budget Halting

- **Original atlas filename:** `M01_OneShot_RenyiKL_CompressionCore.lean`
- **Namespace:** `Erdos142.M01OneShotRenyiKLCompression`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN** worldwide.
Nothing in this module claims an asymptotic upper bound on `r_3(N)` or `r_k(N)` or
resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation due to four mechanical tactic/syntax defects:
1. Single-line `;` tactic chaining after `by omega` inside `nat_cs_1d` (which parsed
   subsequent `have` bindings inside `by omega`), together with the Mathlib tactic
   `push_cast` and unfolded `ih` vs. `let`-bound `S, A, B` before `omega`;
2. Recursive `simp only [natFinSum]` over-unfolding `natFinSum g (t + 1 + 1)` into
   `natFinSum g t + g t + g (t + 1)` while `hle0` remained folded inside the `hmax`
   subproof of `oneshot_Lp_to_translate_increment`;
3. Redundant `; grind` after `simp` closed the `t = 0` base case of `hprog` inside
   `oneshot_codim_budget_compression_halting`.

No mathematical falsehood was found in any of the 10 original theorem statements, and
all 10 original theorems (`natFinSum_congr`, `natFinSum_add`, `natFinSum_const`,
`natFinSum_mono`, `natFinSum_mul_left`, `nat_cs_1d`, `renyi2_support_compression_bound`,
`oneshot_L2m_moment_ladder`, `oneshot_Lp_to_translate_increment`, and
`oneshot_codim_budget_compression_halting`) are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core with constructive proofs (no `Classical.choice`
required).

**Forensic specification finding on Theorem 4 (`oneshot_codim_budget_compression_halting`):**
Although the original Theorem 4 statement is mathematically true verbatim, its six
codimension-budget parameters and hypotheses (`B`, `C_comp`, `V_min`, `hB`, `hvol`,
`hret`) are completely unused in both its proof and conclusion because `hpos : ∀ s,
s <= T → 0 < den s` is assumed independently. To make both sides transparent, this
audited module proves:
- `oneshot_mult_density_halting_minimal`, showing `(q + p)^T * num 0 <= q^T * den 0`
  follows purely from `hpos`, `hleT`, and `hinc` alone;
- `oneshot_codim_volume_floor_survival`, genuinely using `hB`, `hvol`, and `hret` to
  derive `∀ t, t <= T → V_min * B ^ (C_comp * (T - t)) <= den t` (and hence
  `V_min <= den T` and `0 < den t` whenever `1 <= V_min`);
- `oneshot_codim_budget_compression_coupled`, deriving BOTH `(q + p)^T * num 0 <= q^T * den 0`
  and the round-by-round volume floor `V_min * B ^ (C_comp * (T - t)) <= den t` from
  `1 <= B`, `1 <= V_min`, `hleT`, `hvol`, `hret`, and `hinc` without assuming `hpos`;
- `oneshot_codim_compression_budget_monotone`, verifying `C_comp <= C_std` monotonicity
  of the initial volume threshold `V_min * B ^ (C * T) <= den 0`.

**Exact formal boundary:** This module machine-checks elementary, domain-independent
discrete `Nat` inequalities: finite-sum linearity/monotonicity, 1D discrete
Cauchy–Schwarz (`nat_cs_1d`), the Cauchy–Schwarz / Rényi-2 support compression bound
(with exact equality sharpness `renyi2_support_compression_sharp`), the single-step and
iterated `L^1 → L^{2^m}` discrete power-mean ladder (`oneshot_L2m_moment_ladder`,
`oneshot_L2m_iterated_ladder`, `oneshot_L2m_iterated_ladder_sharp`), the discrete
`L^p <= L^∞` averaging principle (`oneshot_Lp_to_translate_increment`, with concrete
non-vacuity and sharp `p = 0` boundary failure `oneshot_Lp_p_zero_boundary`), and
finite-path multiplicative density-increment halting with volume-floor survival (with
universal exact sharpness and positive-step non-vacuity
`nonvacuity_oneshot_codim_budget_compression_halting`). Despite the draft filename and
prose references to Rényi/KL divergence and single-translate density increments, this
file does not formalize KL divergence, probability measures, additive convolutions, Bohr
sets, Kelley–Meka sifting/almost-periodicity, single-round density increments on `Z/NZ`,
or any bound on `r_3(N)` or `r_k(N)`.
-/

namespace Erdos142.M01OneShotRenyiKLCompression


/-! ### Part 1: Elementary `Nat` Finite-Sum Algebra and Discrete Cauchy–Schwarz -/


/-- Finite sum of `f : Nat → Nat` over `{0, ..., k - 1}`. -/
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
  | 0 => by
    simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega


theorem natFinSum_const (c : Nat) : ∀ k, natFinSum (fun _ => c) k = k * c
  | 0 => by
    simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum, natFinSum_const c k, Nat.add_mul, Nat.one_mul]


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
  | 0 => by
    simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]


/-- Elementary `Nat` AM-GM inequality `4 * (u * v) <= (u + v) * (u + v)`. -/
theorem nat_four_mul_le_add_sq (u v : Nat) : 4 * (u * v) <= (u + v) * (u + v) := by
  have hordered : ∀ a b : Nat, a <= b → 4 * (a * b) <= (a + b) * (a + b) := by
    intro a b hab
    have hsub : a + (b - a) = b := Nat.add_sub_of_le hab
    let d := b - a
    have hb : b = a + d := hsub.symm
    rw [hb]
    have hL : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hR : (a + (a + d)) * (a + (a + d)) =
        (4 * (a * a) + 4 * (a * d)) + d * d := by
      have e1 : a + (a + d) = 2 * a + d := by omega
      rw [e1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have e2 : 2 * a * (2 * a) = 4 * (a * a) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
      have e3 : 2 * a * d = 2 * (a * d) := Nat.mul_assoc 2 a d
      have e4 : d * (2 * a) = 2 * (a * d) := by
        rw [Nat.mul_comm d (2 * a), Nat.mul_assoc]
      rw [e2, e3, e4]
      omega
    rw [hL, hR]
    exact Nat.le_add_right _ _
  match Nat.le_total u v with
  | Or.inl huv => exact hordered u v huv
  | Or.inr hvu =>
    have h := hordered v u hvu
    rw [Nat.mul_comm v u, Nat.add_comm v u] at h
    exact h


/-- Exact discrete 1D Cauchy–Schwarz inequality over `Nat`. -/
theorem nat_cs_1d (a b : Nat → Nat) :
    ∀ n, (natFinSum (fun i => a i * b i) n) * (natFinSum (fun i => a i * b i) n) <=
         (natFinSum (fun i => a i * a i) n) * (natFinSum (fun i => b i * b i) n)
  | 0 => by
    simp [natFinSum]
  | n + 1 => by
    have ih := nat_cs_1d a b n
    simp only [natFinSum]
    let S := natFinSum (fun i => a i * b i) n
    let A := natFinSum (fun i => a i * a i) n
    let B := natFinSum (fun i => b i * b i) n
    let x := a n
    let y := b n
    have hih : S * S <= A * B := ih
    have hcross : 2 * S * x * y <= A * (y * y) + B * (x * x) := by
      have hsq : (2 * S * x * y) * (2 * S * x * y) <=
          (A * (y * y) + B * (x * x)) * (A * (y * y) + B * (x * x)) := by
        have h1 : (2 * S * x * y) * (2 * S * x * y) =
            4 * (S * S) * (x * x) * (y * y) := by
          have e4 : 4 = 2 * 2 := rfl
          rw [e4]
          ac_rfl
        have h2 : 4 * (S * S) * (x * x) * (y * y) <= 4 * (A * B) * (x * x) * (y * y) :=
          Nat.mul_le_mul_right (y * y) (Nat.mul_le_mul_right (x * x) (Nat.mul_le_mul_left 4 hih))
        have h3 : 4 * (A * B) * (x * x) * (y * y) <=
            (A * (y * y) + B * (x * x)) * (A * (y * y) + B * (x * x)) := by
          have hprod : 4 * (A * B) * (x * x) * (y * y) =
              4 * ((A * (y * y)) * (B * (x * x))) := by
            ac_rfl
          rw [hprod]
          exact nat_four_mul_le_add_sq (A * (y * y)) (B * (x * x))
        rw [h1]
        exact Nat.le_trans h2 h3
      match Nat.lt_or_ge (A * (y * y) + B * (x * x)) (2 * S * x * y) with
      | Or.inr hle => exact hle
      | Or.inl hgt =>
        have hsq_gt := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
    have hL : (S + x * y) * (S + x * y) = S * S + 2 * S * x * y + (x * x) * (y * y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have e1 : S * (x * y) = x * y * S := Nat.mul_comm S (x * y)
      have e2 : S * (x * y) + x * y * S = 2 * S * x * y := by
        rw [← e1, Nat.mul_assoc 2 S x, Nat.mul_assoc 2 (S * x) y, Nat.mul_assoc S x y]
        omega
      have e3 : (x * y) * (x * y) = (x * x) * (y * y) := by
        rw [Nat.mul_assoc x, Nat.mul_left_comm y x, ← Nat.mul_assoc]
      rw [e3]
      omega
    have hR : (A + x * x) * (B + y * y) =
        A * B + (A * (y * y) + B * (x * x)) + (x * x) * (y * y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x * x) B]
      omega
    change (S + x * y) * (S + x * y) <= (A + x * x) * (B + y * y)
    rw [hL, hR]
    omega


/-! ### Part 2: Exact Integer Rényi-2 Support Compression Bound (Theorem 1 & Sharpness) -/


/-- **THEOREM 1 (EXACT INTEGER RÉNYI-2 SUPPORT COMPRESSION BOUND)**:
    `(∑_{i < N} r i)^2 <= |supp(r)| * (∑_{i < N} (r i)^2)`. -/
theorem renyi2_support_compression_bound (N : Nat) (r : Nat → Nat) :
    (natFinSum r N) * (natFinSum r N) <=
    natFinSum (fun i => if r i = 0 then 0 else 1) N * natFinSum (fun i => r i * r i) N := by
  let ind : Nat → Nat := fun i => if r i = 0 then 0 else 1
  have hcs := nat_cs_1d ind r N
  have h1 : natFinSum (fun i => ind i * r i) N = natFinSum r N := by
    apply natFinSum_congr N
    intro i _
    unfold ind
    by_cases h : r i = 0 <;> simp [h]
  have h2 : natFinSum (fun i => ind i * ind i) N = natFinSum ind N := by
    apply natFinSum_congr N
    intro i _
    unfold ind
    by_cases h : r i = 0 <;> simp [h]
  rw [h1, h2] at hcs
  exact hcs


private theorem natFinSum_prefix_const (k c : Nat) :
    ∀ N, k <= N → natFinSum (fun i => if i < k then c else 0) N = k * c
  | 0, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [natFinSum]
  | n + 1, hk => by
    simp only [natFinSum]
    by_cases hkn : k <= n
    · have hlt : ¬ (n < k) := by omega
      rw [natFinSum_prefix_const k c n hkn]
      simp [hlt]
    · have heq : k = n + 1 := by omega
      subst heq
      have hprefix : natFinSum (fun i => if i < n + 1 then c else 0) n =
          natFinSum (fun _ => c) n := by
        apply natFinSum_congr n
        intro i hi
        have hlt : i < n + 1 := by omega
        simp [hlt]
      rw [hprefix, natFinSum_const, Nat.add_mul, Nat.one_mul]
      simp


/-- Exact sharpness of `renyi2_support_compression_bound`: for EVERY `k <= N` and EVERY
    nonzero height `0 < c`, the uniform `k`-point function `r i := if i < k then c else 0`
    has support cardinality `k` and attains exact equality in Theorem 1. -/
theorem renyi2_support_compression_sharp (N k c : Nat) (hk : k <= N) (hc : 0 < c) :
    let r : Nat → Nat := fun i => if i < k then c else 0
    natFinSum (fun i => if r i = 0 then 0 else 1) N = k ∧
    (natFinSum r N) * (natFinSum r N) =
      natFinSum (fun i => if r i = 0 then 0 else 1) N * natFinSum (fun i => r i * r i) N := by
  intro r
  have hsum : natFinSum r N = k * c := natFinSum_prefix_const k c N hk
  have hsupp : natFinSum (fun i => if r i = 0 then 0 else 1) N = k := by
    have hcongr : natFinSum (fun i => if r i = 0 then 0 else 1) N =
        natFinSum (fun i => if i < k then 1 else 0) N := by
      apply natFinSum_congr N
      intro i _
      unfold r
      by_cases hi : i < k
      · have hne : c ≠ 0 := by omega
        simp [hi, hne]
      · simp [hi]
    rw [hcongr, natFinSum_prefix_const k 1 N hk, Nat.mul_one]
  have hsq : natFinSum (fun i => r i * r i) N = k * (c * c) := by
    have hcongr : natFinSum (fun i => r i * r i) N =
        natFinSum (fun i => if i < k then c * c else 0) N := by
      apply natFinSum_congr N
      intro i _
      unfold r
      by_cases hi : i < k <;> simp [hi]
    rw [hcongr, natFinSum_prefix_const k (c * c) N hk]
  refine ⟨hsupp, ?_⟩
  rw [hsum, hsupp, hsq]
  rw [Nat.mul_assoc k c (k * c), Nat.mul_left_comm c k c, ← Nat.mul_assoc k k (c * c),
      Nat.mul_assoc k k (c * c)]


/-! ### Part 3: Exact All-`m` `L^{2^m}` Moment Hierarchy (Theorem 2, Iterated Ladder & Sharpness) -/


/-- **THEOREM 2 (EXACT ALL-`m` `L^{2^m}` MOMENT HIERARCHY)**:
    `(∑_{i < N} (f i)^(2^m))^2 <= N * (∑_{i < N} (f i)^(2^(m+1)))`. -/
theorem oneshot_L2m_moment_ladder (N m : Nat) (f : Nat → Nat) :
    (natFinSum (fun i => f i ^ (2 ^ m)) N) * (natFinSum (fun i => f i ^ (2 ^ m)) N) <=
    N * natFinSum (fun i => f i ^ (2 ^ (m + 1))) N := by
  have hcs := nat_cs_1d (fun _ => 1) (fun i => f i ^ (2 ^ m)) N
  have h1 : natFinSum (fun i => 1 * f i ^ (2 ^ m)) N = natFinSum (fun i => f i ^ (2 ^ m)) N := by
    apply natFinSum_congr N
    intro _ _
    simp
  have h2 : natFinSum (fun _ => 1 * 1) N = N := by
    rw [natFinSum_const, Nat.mul_one]
  have h3 : natFinSum (fun i => f i ^ (2 ^ m) * f i ^ (2 ^ m)) N =
      natFinSum (fun i => f i ^ (2 ^ (m + 1))) N := by
    apply natFinSum_congr N
    intro i _
    rw [← Nat.pow_add, Nat.pow_succ]
    congr 1
    omega
  rw [h1, h2, h3] at hcs
  exact hcs


/-- Iterated `L^1 → L^{2^m}` discrete power-mean / Jensen moment ladder obtained by
    composing `oneshot_L2m_moment_ladder` across all levels `0, ..., m - 1`:
    `(∑_{i < N} f i)^(2^m) <= N^(2^m - 1) * ∑_{i < N} (f i)^(2^m)`. -/
theorem oneshot_L2m_iterated_ladder (N : Nat) (f : Nat → Nat) :
    ∀ m : Nat,
      (natFinSum f N) ^ (2 ^ m) <= N ^ (2 ^ m - 1) * natFinSum (fun i => f i ^ (2 ^ m)) N
  | 0 => by
    simp only [Nat.pow_zero, Nat.sub_self, Nat.pow_one, Nat.one_mul]
    exact Nat.le_refl _
  | m + 1 => by
    have ih := oneshot_L2m_iterated_ladder N f m
    have hstep := oneshot_L2m_moment_ladder N m f
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]
      omega
    have hsq_ih : (natFinSum f N) ^ (2 ^ (m + 1)) <=
        (N ^ (2 ^ m - 1) * natFinSum (fun i => f i ^ (2 ^ m)) N) *
        (N ^ (2 ^ m - 1) * natFinSum (fun i => f i ^ (2 ^ m)) N) := by
      rw [hpow2, Nat.pow_add]
      exact Nat.mul_le_mul ih ih
    have hrearr :
        (N ^ (2 ^ m - 1) * natFinSum (fun i => f i ^ (2 ^ m)) N) *
        (N ^ (2 ^ m - 1) * natFinSum (fun i => f i ^ (2 ^ m)) N) =
        N ^ ((2 ^ m - 1) + (2 ^ m - 1)) *
        (natFinSum (fun i => f i ^ (2 ^ m)) N * natFinSum (fun i => f i ^ (2 ^ m)) N) := by
      rw [Nat.pow_add]
      ac_rfl
    have hmid := Nat.mul_le_mul_left (N ^ ((2 ^ m - 1) + (2 ^ m - 1))) hstep
    have hexp_pos : 1 <= 2 ^ m := Nat.pow_pos (n := m) (by omega : 0 < 2)
    have hexp_eq : ((2 ^ m - 1) + (2 ^ m - 1)).succ = 2 ^ (m + 1) - 1 := by
      rw [hpow2]
      omega
    have hR : N ^ ((2 ^ m - 1) + (2 ^ m - 1)) *
        (N * natFinSum (fun i => f i ^ (2 ^ (m + 1))) N) =
        N ^ (2 ^ (m + 1) - 1) * natFinSum (fun i => f i ^ (2 ^ (m + 1))) N := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, hexp_eq]
    rw [hrearr] at hsq_ih
    rw [hR] at hmid
    exact Nat.le_trans hsq_ih hmid


/-- Exact sharpness of `oneshot_L2m_iterated_ladder`: every constant function `f _ = c`
    attains exact equality for all `N, m, c : Nat`. -/
theorem oneshot_L2m_iterated_ladder_sharp (N m c : Nat) :
    (natFinSum (fun _ => c) N) ^ (2 ^ m) =
    N ^ (2 ^ m - 1) * natFinSum (fun _ => c ^ (2 ^ m)) N := by
  rw [natFinSum_const, natFinSum_const, Nat.mul_pow]
  have hpos : 1 <= 2 ^ m := Nat.pow_pos (n := m) (by omega : 0 < 2)
  have hexp : (2 ^ m - 1).succ = 2 ^ m := by omega
  rw [← Nat.mul_assoc, ← Nat.pow_succ, hexp]


/-! ### Part 4: Exact One-Shot `L^p →` Single-Translate Averaging (Theorem 3, Boundary & Non-Vacuity) -/


/-- **THEOREM 3 (EXACT ONE-SHOT `L^p` -> SINGLE-TRANSLATE DENSITY INCREMENT)**:
    If `0 < N` and `Λ^p * A_sq^p * N <= N^p * ∑_{s < N} r(s)^p` (`1 <= p`),
    then in ONE SHOT there EXISTS a shift `s0 < N` with **`Λ * A_sq <= N * r s0`**. -/
theorem oneshot_Lp_to_translate_increment (N p Λ A_sq : Nat) (hN : 0 < N) (hp : 1 <= p)
    (r : Nat → Nat)
    (hmom : Λ ^ p * A_sq ^ p * N <= N ^ p * natFinSum (fun s => r s ^ p) N) :
    ∃ s0, s0 < N ∧ Λ * A_sq <= N * r s0 := by
  have hmax : ∀ K (g : Nat → Nat), 0 < K → ∃ s0, s0 < K ∧ natFinSum g K <= K * g s0 := by
    intro K g
    induction K with
    | zero =>
      intro h
      omega
    | succ q ih =>
      intro _
      cases q with
      | zero =>
        exact ⟨0, by omega, by simp [natFinSum]⟩
      | succ t =>
        match ih (by omega) with
        | ⟨s0, hs0, hle0⟩ =>
          by_cases hcmp : g s0 <= g (t + 1)
          · refine ⟨t + 1, by omega, ?_⟩
            rw [natFinSum]
            have hm := Nat.mul_le_mul_left (t + 1) hcmp
            rw [Nat.add_mul, Nat.one_mul]
            omega
          · refine ⟨s0, by omega, ?_⟩
            rw [natFinSum]
            rw [Nat.add_mul, Nat.one_mul]
            omega
  match hmax N (fun s => r s ^ p) hN with
  | ⟨s0, hs0, hle_s0⟩ =>
    refine ⟨s0, hs0, ?_⟩
    have hpow : (Λ * A_sq) ^ p * N <= (N * r s0) ^ p * N := by
      have h1 : (Λ * A_sq) ^ p * N = Λ ^ p * A_sq ^ p * N := by
        rw [Nat.mul_pow]
      have h2 := Nat.mul_le_mul_left (N ^ p) hle_s0
      have h3 : N ^ p * (N * r s0 ^ p) = (N * r s0) ^ p * N := by
        rw [Nat.mul_pow, Nat.mul_comm N (r s0 ^ p), ← Nat.mul_assoc]
      rw [h1]
      rw [h3] at h2
      exact Nat.le_trans hmom h2
    have hpow' : (Λ * A_sq) ^ p <= (N * r s0) ^ p := Nat.le_of_mul_le_mul_right hpow hN
    match Nat.lt_or_ge (N * r s0) (Λ * A_sq) with
    | Or.inr hle => exact hle
    | Or.inl hlt =>
      have hpow_lt : ∀ (k a b : Nat), 1 <= k → a < b → a ^ k < b ^ k := by
        intro k a b hk hab
        induction k with
        | zero => omega
        | succ q ih =>
          cases q with
          | zero =>
            simp [hab]
          | succ t =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1 := ih (by omega)
            have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < b)
            have h3 := Nat.mul_le_mul_left (a ^ (t + 1)) (Nat.le_of_lt hab)
            exact Nat.lt_of_le_of_lt h3 h2
      have hlt_pow := hpow_lt p (N * r s0) (Λ * A_sq) hp hlt
      omega


/-- Sharp necessity of `hp : 1 <= p` in `oneshot_Lp_to_translate_increment`: at `p = 0`,
    for every `0 < N`, `0 < Λ`, `0 < A_sq`, the index set `{0, ..., N - 1}` is nonempty
    (`0 < N`), the moment premise holds trivially for `r := fun _ => 0`, yet the conclusion
    `∃ s0 < N, Λ * A_sq <= N * r s0` is false. -/
theorem oneshot_Lp_p_zero_boundary (N Λ A_sq : Nat) (hN : 0 < N) (hΛ : 0 < Λ) (hA : 0 < A_sq) :
    (∃ s0, s0 < N) ∧
    Λ ^ 0 * A_sq ^ 0 * N <= N ^ 0 * natFinSum (fun _ => (0 : Nat) ^ 0) N ∧
    ¬ (∃ s0, s0 < N ∧ Λ * A_sq <= N * 0) := by
  refine ⟨⟨0, hN⟩, ?_, ?_⟩
  · simp [natFinSum_const]
  · intro ⟨_, _, hle⟩
    have hpos : 0 < Λ * A_sq := Nat.mul_pos hΛ hA
    rw [Nat.mul_zero] at hle
    omega


/-- Concrete nontrivial non-vacuity witness for `oneshot_Lp_to_translate_increment`:
    at `N = 4, p = 2, Λ = 2, A_sq = 5`, the non-constant function `r s := if s = 2 then 5 else 1`
    satisfies the `L^2` moment bound `400 <= 448`, and the unique peak shift `s0 = 2 < 4`
    satisfies `Λ * A_sq = 10 <= 20 = N * r 2` (whereas every `s ≠ 2` has `N * r s = 4 < 10`). -/
theorem nonvacuity_oneshot_Lp_to_translate_increment :
    let N := 4
    let p := 2
    let Λ := 2
    let A_sq := 5
    let r : Nat → Nat := fun s => if s = 2 then 5 else 1
    0 < N ∧ 1 <= p ∧
    Λ ^ p * A_sq ^ p * N <= N ^ p * natFinSum (fun s => r s ^ p) N ∧
    (∃ s0, s0 < N ∧ Λ * A_sq <= N * r s0) ∧
    (∀ s, s < N → s ≠ 2 → N * r s < Λ * A_sq) := by
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · decide
  · exact oneshot_Lp_to_translate_increment 4 2 2 5 (by omega) (by omega)
      (fun s => if s = 2 then 5 else 1) (by decide)
  · intro s hs hne
    simp only [hne, ↓reduceIte]
    omega


/-! ### Part 5: Exact Multiplicative Halting & Coupled Codimension-Budget Volume Survival (Theorem 4) -/


/-- Minimal-hypothesis multiplicative density-increment halting bound:
    the inequality `(q + p)^T * num 0 <= q^T * den 0` follows purely from `hpos`, `hleT`,
    and `hinc`, without using any codimension-budget parameters `B, C_comp, V_min` or
    volume-retention assumptions `hB, hvol, hret`. -/
theorem oneshot_mult_density_halting_minimal (p q T : Nat) (num den : Nat → Nat)
    (hpos : ∀ s, s <= T → 0 < den s) (hleT : num T <= den T)
    (hinc : ∀ s, s < T → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) :
    (q + p) ^ T * num 0 <= q ^ T * den 0 := by
  have hprog : ∀ t, t <= T → (q + p) ^ t * num 0 * den t <= q ^ t * num t * den 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hst := hinc r (by omega)
      have hdr := hpos r (by omega)
      have h1 := Nat.mul_le_mul_left (q + p) (Nat.mul_le_mul_right (den (r + 1)) ih')
      have h2 := Nat.mul_le_mul_left (q ^ r) (Nat.mul_le_mul_right (den 0) hst)
      have hL : (q + p) * ((q + p) ^ r * num 0 * den r * den (r + 1)) =
          ((q + p) ^ (r + 1) * num 0 * den (r + 1)) * den r := by
        rw [Nat.pow_succ (q + p) r]
        ac_rfl
      have hM : (q + p) * (q ^ r * num r * den 0 * den (r + 1)) =
          q ^ r * ((q + p) * num r * den (r + 1) * den 0) := by
        ac_rfl
      have hR : q ^ r * (q * num (r + 1) * den r * den 0) =
          (q ^ (r + 1) * num (r + 1) * den 0) * den r := by
        rw [Nat.pow_succ q r]
        ac_rfl
      rw [hL, hM] at h1
      rw [hR] at h2
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hdr
  have hT := hprog T (Nat.le_refl T)
  have htop : q ^ T * num T * den 0 <= (q ^ T * den 0) * den T := by
    have h1 := Nat.mul_le_mul_right (den 0) (Nat.mul_le_mul_left (q ^ T) hleT)
    have hr : q ^ T * den T * den 0 = (q ^ T * den 0) * den T := by
      rw [Nat.mul_assoc (q ^ T) (den T) (den 0), Nat.mul_comm (den T) (den 0),
          ← Nat.mul_assoc (q ^ T) (den 0) (den T)]
    rw [hr] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hT htop) (hpos T (Nat.le_refl T))


/-- **THEOREM 4 (EXACT ONE-SHOT `(codim × rounds)` COMPRESSION HALTING LAW)**:
    Original verbatim statement preserved without weakening. As documented in the module
    header and `oneshot_mult_density_halting_minimal`, `hB`, `hvol`, and `hret` are not
    needed to deduce `(q + p)^T * num 0 <= q^T * den 0` once `hpos` is assumed; see
    `oneshot_codim_volume_floor_survival` and `oneshot_codim_budget_compression_coupled`
    below for the genuinely coupled codimension-budget volume-survival law. -/
theorem oneshot_codim_budget_compression_halting (B C_comp V_min p q T : Nat) (hB : 1 <= B)
    (num den : Nat → Nat) (hpos : ∀ s, s <= T → 0 < den s) (hleT : num T <= den T)
    (hvol : V_min * B ^ (C_comp * T) <= den 0)
    (hret : ∀ s, s < T → den s <= den (s + 1) * B ^ C_comp)
    (hinc : ∀ s, s < T → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) :
    (q + p) ^ T * num 0 <= q ^ T * den 0 := by
  let _ := hB
  let _ := hvol
  let _ := hret
  exact oneshot_mult_density_halting_minimal p q T num den hpos hleT hinc


/-- Exact round-by-round volume-floor survival under compressed per-round codimension cost
    `C_comp`: if `1 <= B`, `V_min * B^(C_comp * T) <= den 0`, and
    `den s <= den (s + 1) * B^C_comp` for all `s < T`, then at EVERY round `t <= T`,
    `V_min * B^(C_comp * (T - t)) <= den t` (in particular, `V_min <= den T`). -/
theorem oneshot_codim_volume_floor_survival (B C_comp V_min T : Nat) (hB : 1 <= B)
    (den : Nat → Nat)
    (hvol : V_min * B ^ (C_comp * T) <= den 0)
    (hret : ∀ s, s < T → den s <= den (s + 1) * B ^ C_comp) :
    ∀ t, t <= T → V_min * B ^ (C_comp * (T - t)) <= den t := by
  have hcum : ∀ t, t <= T → den 0 <= den t * B ^ (C_comp * t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hst := hret r (by omega)
      have h1 := Nat.mul_le_mul_right (B ^ (C_comp * r)) hst
      have hmul : den (r + 1) * B ^ C_comp * B ^ (C_comp * r) =
          den (r + 1) * B ^ (C_comp * (r + 1)) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm C_comp (C_comp * r)]
      rw [hmul] at h1
      exact Nat.le_trans ih' h1
  intro t ht
  have hsplit : C_comp * T = C_comp * (T - t) + C_comp * t := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hcomb : (V_min * B ^ (C_comp * (T - t))) * B ^ (C_comp * t) <=
      den t * B ^ (C_comp * t) := by
    have hL : (V_min * B ^ (C_comp * (T - t))) * B ^ (C_comp * t) =
        V_min * B ^ (C_comp * T) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← hsplit]
    rw [hL]
    exact Nat.le_trans hvol (hcum t ht)
  have hpow_pos : 0 < B ^ (C_comp * t) := Nat.pow_pos (n := C_comp * t) (by omega : 0 < B)
  exact Nat.le_of_mul_le_mul_right hcomb hpow_pos


/-- Genuinely coupled codimension-compression halting + volume-survival theorem:
    assuming `1 <= B` and `1 <= V_min`, the initial volume budget `hvol` and per-round
    codimension retention `hret` AUTOMATICALLY imply `0 < den t` for all `t <= T` (so no
    separate `hpos` assumption is needed), yielding BOTH the multiplicative density-increment
    halting bound `(q + p)^T * num 0 <= q^T * den 0` AND the exact round-by-round volume
    floor `V_min * B^(C_comp * (T - t)) <= den t` (in particular, `V_min <= den T`). -/
theorem oneshot_codim_budget_compression_coupled (B C_comp V_min p q T : Nat)
    (hB : 1 <= B) (hV : 1 <= V_min) (num den : Nat → Nat)
    (hleT : num T <= den T)
    (hvol : V_min * B ^ (C_comp * T) <= den 0)
    (hret : ∀ s, s < T → den s <= den (s + 1) * B ^ C_comp)
    (hinc : ∀ s, s < T → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) :
    (q + p) ^ T * num 0 <= q ^ T * den 0 ∧
    (∀ t, t <= T → V_min * B ^ (C_comp * (T - t)) <= den t) ∧
    V_min <= den T := by
  have hsurv := oneshot_codim_volume_floor_survival B C_comp V_min T hB den hvol hret
  have hpos : ∀ s, s <= T → 0 < den s := by
    intro s hs
    have hfloor := hsurv s hs
    have hpow_pos : 0 < B ^ (C_comp * (T - s)) :=
      Nat.pow_pos (n := C_comp * (T - s)) (by omega : 0 < B)
    have hprod_pos : 0 < V_min * B ^ (C_comp * (T - s)) := Nat.mul_pos (by omega) hpow_pos
    omega
  have hhalt := oneshot_mult_density_halting_minimal p q T num den hpos hleT hinc
  have hVT : V_min <= den T := by
    have h := hsurv T (Nat.le_refl T)
    simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at h
    exact h
  exact ⟨hhalt, hsurv, hVT⟩


/-- Monotonicity of the initial ambient-size budget under codimension compression:
    lowering per-round codimension cost from `C_std` down to `C_comp <= C_std` lowers the
    required initial volume `V_min * B^(C_comp * T) <= V_min * B^(C_std * T)`. -/
theorem oneshot_codim_compression_budget_monotone (B C_comp C_std V_min T den0 : Nat)
    (hB : 1 <= B) (hC : C_comp <= C_std) (hstd : V_min * B ^ (C_std * T) <= den0) :
    V_min * B ^ (C_comp * T) <= den0 := by
  have hexp : C_comp * T <= C_std * T := Nat.mul_le_mul_right T hC
  have hpow : B ^ (C_comp * T) <= B ^ (C_std * T) := Nat.pow_le_pow_right (by omega) hexp
  exact Nat.le_trans (Nat.mul_le_mul_left V_min hpow) hstd


/-- Universal exact sharpness and concrete positive-step non-vacuity of
    `oneshot_codim_budget_compression_halting` and `oneshot_codim_budget_compression_coupled`:
    (1) for ALL `B >= 1`, `C_comp`, `V_min >= 1`, `p`, `q >= 1`, `T`, there exist explicit
    sequences `num, den : Nat → Nat` satisfying every hypothesis of Theorem 4 and attaining
    exact equality `(q + p)^T * num 0 = q^T * den 0`; and
    (2) the concrete positive-step witness `B = 2, C_comp = 1, V_min = 4, p = 1, q = 2, T = 2`
    has strict initial density `0 < num 0 = 4 < 16 = den 0`, exact terminal volume
    `den 2 = 4 = V_min`, and satisfies all hypotheses of both theorems. -/
theorem nonvacuity_oneshot_codim_budget_compression_halting :
    (∀ B C_comp V_min p q T : Nat, 1 <= B → 1 <= V_min → 1 <= q →
      ∃ num den : Nat → Nat,
        (∀ s, s <= T → 0 < den s) ∧
        num T <= den T ∧
        V_min * B ^ (C_comp * T) <= den 0 ∧
        (∀ s, s < T → den s <= den (s + 1) * B ^ C_comp) ∧
        (∀ s, s < T → (q + p) * num s * den (s + 1) <= q * num (s + 1) * den s) ∧
        (q + p) ^ T * num 0 = q ^ T * den 0) ∧
    (∃ num den : Nat → Nat,
      0 < num 0 ∧ num 0 < den 0 ∧ den 2 = 4 ∧
      (∀ s, s <= 2 → 0 < den s) ∧
      num 2 <= den 2 ∧
      4 * 2 ^ (1 * 2) <= den 0 ∧
      (∀ s, s < 2 → den s <= den (s + 1) * 2 ^ 1) ∧
      (∀ s, s < 2 → (2 + 1) * num s * den (s + 1) <= 2 * num (s + 1) * den s) ∧
      (2 + 1) ^ 2 * num 0 <= 2 ^ 2 * den 0) := by
  refine ⟨?_, ?_⟩
  · intro B C_comp V_min p q T hB hV hq
    let K := B ^ C_comp
    let num : Nat → Nat := fun s => V_min * q ^ (T - s) * (q + p) ^ s * K ^ (T - s)
    let den : Nat → Nat := fun s => V_min * (q + p) ^ T * K ^ (T - s)
    have hKpos : 0 < K := Nat.pow_pos (n := C_comp) (by omega : 0 < B)
    have hqp_pos : 0 < q + p := by omega
    refine ⟨num, den, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s _
      exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (n := T) hqp_pos))
        (Nat.pow_pos (n := T - s) hKpos)
    · simp only [num, den, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_refl _
    · simp only [den, Nat.sub_zero]
      have hKT : K ^ T = B ^ (C_comp * T) := (Nat.pow_mul B C_comp T).symm
      rw [hKT]
      have h1 : 1 <= (q + p) ^ T := Nat.pow_pos (n := T) hqp_pos
      have h2 := Nat.mul_le_mul_right (B ^ (C_comp * T)) (Nat.mul_le_mul_left V_min h1)
      rw [Nat.mul_one] at h2
      exact h2
    · intro s hs
      simp only [den]
      have hsub : T - s = (T - (s + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_refl _
    · intro s hs
      simp only [num, den]
      have hsub : T - s = (T - (s + 1)) + 1 := by omega
      have hL : (q + p) * (V_min * q ^ (T - s) * (q + p) ^ s * K ^ (T - s)) *
          (V_min * (q + p) ^ T * K ^ (T - (s + 1))) =
          q * (V_min * q ^ (T - (s + 1)) * (q + p) ^ (s + 1) * K ^ (T - (s + 1))) *
          (V_min * (q + p) ^ T * K ^ (T - s)) := by
        rw [hsub, Nat.pow_succ q (T - (s + 1)), Nat.pow_succ (q + p) s]
        ac_rfl
      rw [hL]
      exact Nat.le_refl _
    · simp only [num, den, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
      ac_rfl
  · let num : Nat → Nat
      | 0 => 4
      | 1 => 3
      | _ => 3
    let den : Nat → Nat
      | 0 => 16
      | 1 => 8
      | _ => 4
    have hpos_w : ∀ s, s <= 2 → 0 < den s := by
      intro s hs
      match s with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | _ + 3 => omega
    have hret_w : ∀ s, s < 2 → den s <= den (s + 1) * 2 ^ 1 := by
      intro s hs
      match s with
      | 0 => decide
      | 1 => decide
      | _ + 2 => omega
    have hinc_w : ∀ s, s < 2 → (2 + 1) * num s * den (s + 1) <= 2 * num (s + 1) * den s := by
      intro s hs
      match s with
      | 0 => decide
      | 1 => decide
      | _ + 2 => omega
    have hcoupled := oneshot_codim_budget_compression_coupled 2 1 4 1 2 2
      (by omega) (by omega) num den (by decide) (by decide) hret_w hinc_w
    exact ⟨num, den, by decide, by decide, by decide, hpos_w, by decide, by decide,
      hret_w, hinc_w, hcoupled.1⟩


end Erdos142.M01OneShotRenyiKLCompression
