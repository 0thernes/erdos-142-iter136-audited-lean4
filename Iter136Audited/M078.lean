set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M078 — Centered-Parabola Multi-Shell Rankin `(2*m + 1)`- and `(2*m + 2)`-AP-Free Integer Lower Bounds

- **Original atlas filename:** `M13_M14_M39_M40_CenteredRankin_AllK.lean`
- **Namespace:** `Erdos142.M13M14M39M40CenteredRankin`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module resolves the open
conjecture or establishes a sharp asymptotic formula for `r_k(N)`.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to proof-script and tactic defects: mismatched `natFinSum_swap`
base case, looping `simp` in `natFinSum_base_split`, single-line `have ... := by ...; ...`
scoping errors, over-unfolding of `inBox`, missing commutativity/distributivity rewrites
for `omega`, Mathlib-only `push_cast`, non-structural recursion in
`noCarry_kAP_digit_linear`, the `Int.le_total 1 δ` boundary slip at `δ = 1` in
`centered_parabola_at_most_2_hits`, `List.count` / `getElem!` simplification mismatches in
`list_pigeonhole_3hits_of_gt2m`, an aborted initial proof branch in
`top_m_sublist_pigeonhole` plus an unused broken `hswap` helper in
`top_m_sublist_pigeonhole_clean`, and `List.erase_cons_tail` / `List.contains` mismatches.
No mathematical defects were found in any of the 22 original theorem statements. All 22
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core.

**Exact formal boundary:** This module unconditionally formalizes, in pure integer
arithmetic over `Nat` and `Int` (zero real numbers, zero Mathlib), (1) base-`b` finite-sum
splitting, box cardinality `(M + 1) ^ d`, digit uniqueness, and zero-carry coordinatewise
3-AP and `k`-AP digit linearity on `{0, ..., M}^d` embedded in `{0, ..., b^d - 1}` whenever
`2 * M < b`; (2) the exact centered-parabola shell bound
`centeredParabola b M d x <= d * (M * M / 4)` and strict discrete concavity 2-hit theorem
(`centered_parabola_at_most_2_hits`), showing that along any nontrivial `k`-AP inside
`{0, ..., M}^d` (`2 * M < b`), the centered parabola `G(x) = ∑_{i < d} x_i * (M - x_i)`
takes any given value at most twice; (3) the list 3-hit pigeonhole lemma
(`list_pigeonhole_3hits_of_gt2m`) and top-`m` sublist pigeonhole inequality
(`top_m_sublist_pigeonhole` / `top_m_sublist_pigeonhole_clean`); and (4) the unconditional
integer multi-shell lower bounds `centered_rankin_mshell_4x_sharper_allk` and
`centered_rankin_even_k_corollary`: for all `d, M, m` with `1 <= m <= d * (M * M / 4) + 1`,
there exists a `(2 * m + 1)`-AP-free (hence `(2 * m + 2)`-AP-free) subset
`A ⊆ {0, ..., (2 * M + 1)^d - 1}` satisfying
`m * (M + 1) ^ d <= (d * (M * M / 4) + 1) * |A|` (a factor-of-4 shell-count reduction
relative to the uncentered sphere denominator `d * M ^ 2 + 1`). Real-analytic parameter
optimization yielding `N * exp(-c * sqrt(log N))` and Rankin's iterated higher-`k`
exponent `exp(-c * (log N)^(1 / ceil(log_2 k)))` are external to this Lean file (for
`m >= 2`, taking a union of `m` shells improves the multiplicative factor by `m` rather
than the exponent).
-/

namespace Erdos142.M13M14M39M40CenteredRankin

/-! ### Private Arithmetic Helpers -/

private theorem int_sq_nonneg (x : Int) : (0 : Int) <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : (0 : Int) <= -x := by omega
    have h1 : (0 : Int) <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

private theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : (1 : Int) <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h =>
    have h1 : (1 : Int) <= x := by omega
    have hmul := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  | Or.inr h =>
    have hn : (1 : Int) <= -x := by omega
    have hmul := Int.mul_le_mul hn hn (by omega) (by omega)
    have hre : (-x) * (-x) = x * x := by grind
    omega

/-! ### Part 1: Finite Sums, Base-`b` Digit Arithmetic & No-Carry `(2m+1)`-AP Embedding -/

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

theorem natFinSum_base_split (b : Nat) (hb : 0 < b) (f : Nat → Nat) :
    ∀ m, natFinSum f (b * m) = natFinSum (fun r => natFinSum (fun q => f (r + b * q)) m) b
  | 0 => by
    simp only [Nat.mul_zero, natFinSum]
    rw [natFinSum_zero]
  | m + 1 => by
    have hsplit : ∀ k, natFinSum f (b * m + k) =
        natFinSum f (b * m) + natFinSum (fun r => f (r + b * m)) k := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ r ihr =>
        have he : b * m + (r + 1) = (b * m + r) + 1 := by omega
        rw [he]
        simp only [natFinSum]
        rw [ihr, Nat.add_comm r (b * m)]
        omega
    rw [Nat.mul_succ, hsplit b, natFinSum_base_split b hb f m]
    rw [← natFinSum_add (fun r => natFinSum (fun q => f (r + b * q)) m)
                        (fun r => f (r + b * m)) b]
    apply natFinSum_congr b
    intro r _
    simp [natFinSum]

def digitAt (b x i : Nat) : Nat := (x / b ^ i) % b

def inBox (b M : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | d + 1, x => decide (x % b <= M) && inBox b M d (x / b)

theorem inBox_iff (b M : Nat) (hb : 0 < b) :
    ∀ d x, inBox b M d x = true ↔ x < b ^ d ∧ ∀ i, i < d → digitAt b x i <= M
  | 0, x => by simp [inBox]
  | d + 1, x => by
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]
    rw [inBox_iff b M hb d (x / b)]
    have hsh : ∀ r, digitAt b x (r + 1) = digitAt b (x / b) r := fun r => by
      unfold digitAt
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    constructor
    · intro ⟨h0, hdiv, hall⟩
      refine ⟨?_, ?_⟩
      · have hmod : x % b < b := Nat.mod_lt x hb
        have hle : x / b + 1 <= b ^ d := Nat.succ_le_of_lt hdiv
        have hmul : (x / b + 1) * b <= b ^ d * b := Nat.mul_le_mul_right b hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hcomm : b * (x / b) = (x / b) * b := Nat.mul_comm b (x / b)
        have hd := Nat.div_add_mod x b
        rw [Nat.pow_succ]
        omega
      · intro i hi
        cases i with
        | zero =>
          unfold digitAt
          simp only [Nat.pow_zero, Nat.div_one]
          exact h0
        | succ r =>
          rw [hsh r]
          exact hall r (by omega)
    · intro ⟨hx, hall⟩
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hall 0 (Nat.zero_lt_succ d)
        unfold digitAt at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        exact h0
      · rw [Nat.pow_succ] at hx
        exact (Nat.div_lt_iff_lt_mul hb).mpr hx
      · intro r hr
        rw [← hsh r]
        exact hall (r + 1) (by omega)

theorem box_card_eq (b M : Nat) (hMb : M < b) :
    ∀ d, natFinSum (fun x => if inBox b M d x then 1 else 0) (b ^ d) = (M + 1) ^ d
  | 0 => by simp [inBox, natFinSum]
  | d + 1 => by
    have hb : 0 < b := by omega
    rw [Nat.pow_succ, Nat.mul_comm, natFinSum_base_split b hb]
    have h1 : ∀ r, r < b →
        natFinSum (fun q => if inBox b M (d + 1) (r + b * q) then 1 else 0) (b ^ d) =
        if r <= M then (M + 1) ^ d else 0 := by
      intro r hr
      have hc : ∀ q, q < b ^ d →
          (if inBox b M (d + 1) (r + b * q) then 1 else 0) =
          if r <= M then (if inBox b M d q then 1 else 0) else 0 := by
        intro q _
        change (if (decide ((r + b * q) % b <= M) && inBox b M d ((r + b * q) / b)) then 1 else 0) = _
        have hm : (r + b * q) % b = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + b * q) / b = q := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hm, hd]
        by_cases hle : r <= M <;> simp [hle]
      rw [natFinSum_congr (b ^ d) hc]
      by_cases hle : r <= M
      · simp [hle, box_card_eq b M hMb d]
      · simp [hle, natFinSum_zero]
    rw [natFinSum_congr b h1]
    have hsp : ∀ k, natFinSum (fun r => if r <= M then (M + 1) ^ d else 0) k =
        (if k <= M + 1 then k else M + 1) * (M + 1) ^ d := by
      intro k
      induction k with
      | zero => simp [natFinSum]
      | succ t iht =>
        simp only [natFinSum]
        rw [iht]
        by_cases ht : t <= M
        · have h1' : t <= M + 1 := by omega
          have h2' : t + 1 <= M + 1 := by omega
          simp only [ht, h1', h2', ite_true]
          rw [Nat.add_mul, Nat.one_mul]
        · have h1' : ¬(t + 1 <= M + 1) := by omega
          by_cases heq : t = M + 1
          · subst heq
            simp [ht, h1']
          · have h2' : ¬(t <= M + 1) := by omega
            simp [ht, h1', h2']
    have hres := hsp b
    have hnot : ¬(b <= M + 1) ∨ b = M + 1 := by omega
    cases hnot with
    | inl h =>
      rw [hres]
      simp [h, Nat.pow_succ, Nat.mul_comm]
    | inr h =>
      rw [hres, h]
      simp [Nat.pow_succ, Nat.mul_comm]

theorem noCarry_3ap_digits (b M : Nat) (hMb : 2 * M < b) :
    ∀ d x y z,
      inBox b M d x = true → inBox b M d y = true → inBox b M d z = true →
      x + z = 2 * y →
      ∀ i, i < d → digitAt b x i + digitAt b z i = 2 * digitAt b y i
  | 0, _, _, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | d + 1, x, y, z, hx, hy, hz, hsum, i, hi => by
    have hb : 0 < b := by omega
    have ⟨hx0, hx'⟩ := (Bool.and_eq_true _ _).mp hx
    have hxM : x % b <= M := of_decide_eq_true hx0
    have ⟨hy0, hy'⟩ := (Bool.and_eq_true _ _).mp hy
    have hyM : y % b <= M := of_decide_eq_true hy0
    have ⟨hz0, hz'⟩ := (Bool.and_eq_true _ _).mp hz
    have hzM : z % b <= M := of_decide_eq_true hz0
    have dx := Nat.div_add_mod x b
    have dy := Nat.div_add_mod y b
    have dz := Nat.div_add_mod z b
    have hlin : b * (x / b + z / b) + (x % b + z % b) = b * (2 * (y / b)) + 2 * (y % b) := by
      have hL : b * (x / b + z / b) + (x % b + z % b) = x + z := by
        rw [Nat.mul_add]
        omega
      have hR : b * (2 * (y / b)) + 2 * (y % b) = 2 * y := by
        have h2y : b * (2 * (y / b)) = 2 * (b * (y / b)) := by grind
        omega
      omega
    have hmod_eq : x % b + z % b = 2 * (y % b) := by
      have hmod := congrArg (fun n => n % b) hlin
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : x % b + z % b < b),
          Nat.mod_eq_of_lt (by omega : 2 * (y % b) < b)] at hmod
      exact hmod
    have hdiv_eq : x / b + z / b = 2 * (y / b) := by
      have hm : b * (x / b + z / b) = b * (2 * (y / b)) := by omega
      exact Nat.eq_of_mul_eq_mul_left hb hm
    cases i with
    | zero =>
      unfold digitAt
      simp only [Nat.pow_zero, Nat.div_one]
      exact hmod_eq
    | succ r =>
      have hsh : ∀ u, digitAt b u (r + 1) = digitAt b (u / b) r := fun u => by
        unfold digitAt
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hsh x, hsh y, hsh z]
      exact noCarry_3ap_digits b M hMb d (x / b) (y / b) (z / b) hx' hy' hz' hdiv_eq r (by omega)

theorem digits_eq_implies_eq (b : Nat) (hb : 0 < b) :
    ∀ d x y, x < b ^ d → y < b ^ d → (∀ i, i < d → digitAt b x i = digitAt b y i) → x = y
  | 0, x, y, hx, hy, _ => by
    simp at hx hy
    omega
  | d + 1, x, y, hx, hy, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ d)
    unfold digitAt at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hsh : ∀ u r, digitAt b u (r + 1) = digitAt b (u / b) r := fun u r => by
      unfold digitAt
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [Nat.pow_succ] at hx hy
    have hd := digits_eq_implies_eq b hb d (x / b) (y / b)
      ((Nat.div_lt_iff_lt_mul hb).mpr hx)
      ((Nat.div_lt_iff_lt_mul hb).mpr hy)
      (fun r hr => by
        rw [← hsh x r, ← hsh y r]
        exact hall (r + 1) (by omega))
    have dx := Nat.div_add_mod x b
    have dy := Nat.div_add_mod y b
    rw [hd, h0] at dx
    omega

/-! ### Part 2: Exact Strict-Concavity 2-Hit Theorem for Centered Parabola `G(x) = ∑ x_i * (M - x_i)` -/

def centeredParabola (b M d x : Nat) : Nat :=
  natFinSum (fun i => digitAt b x i * (M - digitAt b x i)) d

theorem prod_sub_le_quarter_sq (M a : Nat) (ha : a <= M) : a * (M - a) <= M * M / 4 := by
  have h4 : 4 * (a * (M - a)) <= M * M := by
    have hsq : (0 : Int) <= (2 * (a : Int) - (M : Int)) * (2 * (a : Int) - (M : Int)) :=
      int_sq_nonneg (2 * (a : Int) - (M : Int))
    have hs : ((M - a : Nat) : Int) = (M : Int) - (a : Int) := Int.ofNat_sub ha
    have hid : ((4 * (a * (M - a)) : Nat) : Int) +
        (2 * (a : Int) - (M : Int)) * (2 * (a : Int) - (M : Int)) = ((M * M : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hs]
      grind
    omega
  omega

theorem centeredParabola_le (b M d x : Nat) (hall : ∀ i, i < d → digitAt b x i <= M) :
    centeredParabola b M d x <= d * (M * M / 4) := by
  unfold centeredParabola
  have hs := natFinSum_mono d (fun i hi => prod_sub_le_quarter_sq M (digitAt b x i) (hall i hi))
  rw [natFinSum_const] at hs
  exact hs

/-- Digit linearity along an entire `k`-AP in `{0..M}^d` (base `b > 2*M` suffices for every `k >= 3`):
    if `x + t * step ∈ inBox b M d` for all `t < k`, then for every `i < d` and every `t < k`,
    `digitAt b (x + t * step) i` is an exact integer AP `a_i + t * δ_i`. -/
theorem noCarry_kAP_digit_linear (b M d x step k : Nat) (hMb : 2 * M < b)
    (hbox : ∀ t, t < k → inBox b M d (x + t * step) = true) :
    ∀ t, t < k → ∀ i, i < d →
      ((digitAt b (x + t * step) i : Int) - (digitAt b x i : Int)) =
      (t : Int) * ((digitAt b (x + step) i : Int) - (digitAt b x i : Int)) := by
  have hpair : ∀ t,
      (t < k → ∀ i, i < d →
        ((digitAt b (x + t * step) i : Int) - (digitAt b x i : Int)) =
        (t : Int) * ((digitAt b (x + step) i : Int) - (digitAt b x i : Int))) ∧
      (t + 1 < k → ∀ i, i < d →
        ((digitAt b (x + (t + 1) * step) i : Int) - (digitAt b x i : Int)) =
        ((t + 1 : Nat) : Int) * ((digitAt b (x + step) i : Int) - (digitAt b x i : Int))) := by
    intro t
    induction t with
    | zero =>
      constructor
      · intro _ _ _; simp
      · intro _ _ _; simp
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      intro hr2 i hi
      have hsum : (x + r * step) + (x + (r + 2) * step) = 2 * (x + (r + 1) * step) := by grind
      have h3 := noCarry_3ap_digits b M hMb d (x + r * step) (x + (r + 1) * step) (x + (r + 2) * step)
        (hbox r (by omega)) (hbox (r + 1) (by omega)) (hbox (r + 2) (by omega)) hsum i hi
      have ih0 := ih.1 (by omega) i hi
      have ih1 := ih.2 (by omega) i hi
      have h3z : (digitAt b (x + r * step) i : Int) + (digitAt b (x + (r + 2) * step) i : Int) =
                 2 * (digitAt b (x + (r + 1) * step) i : Int) := by omega
      have hcast1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      have hcast2 : ((r + 1 + 1 : Nat) : Int) = (r : Int) + 2 := by omega
      have heq_step : x + (r + 1 + 1) * step = x + (r + 2) * step := rfl
      rw [heq_step, hcast2]
      rw [hcast1] at ih1
      grind
  intro t ht
  exact (hpair t).1 ht

/-- **MAIN THEOREM 1 (EXACT CENTERED-PARABOLA 2-HIT THEOREM FOR ALL `k`-APs)**:
    Along any nontrivial `k`-AP `x_t = x + t * step` (`step > 0`) inside `{0..M}^d` (`2*M < b`),
    for any three strictly ordered indices `t1 < t2 < t3 < k`, it is impossible that
    `G(x_{t1}) = G(x_{t2}) = G(x_{t3})`. -/
theorem centered_parabola_at_most_2_hits (b M d x step k t1 t2 t3 : Nat)
    (hMb : 2 * M < b) (hstep : 0 < step) (ht12 : t1 < t2) (ht23 : t2 < t3) (ht3k : t3 < k)
    (hbox : ∀ t, t < k → inBox b M d (x + t * step) = true)
    (heq1 : centeredParabola b M d (x + t1 * step) = centeredParabola b M d (x + t2 * step))
    (heq2 : centeredParabola b M d (x + t3 * step) = centeredParabola b M d (x + t2 * step)) :
    False := by
  have hb : 0 < b := by omega
  have hlin := noCarry_kAP_digit_linear b M d x step k hMb hbox
  have hex_i0 : ∃ i0, i0 < d ∧ digitAt b (x + step) i0 ≠ digitAt b x i0 := by
    by_cases hex : ∃ i0, i0 < d ∧ digitAt b (x + step) i0 ≠ digitAt b x i0
    · exact hex
    · exfalso
      have hall_eq : ∀ i, i < d → digitAt b (x + step) i = digitAt b x i := by
        intro i hi
        by_cases h : digitAt b (x + step) i = digitAt b x i
        · exact h
        · exact absurd ⟨i, hi, h⟩ hex
      have hb0 : inBox b M d x = true := by
        have h := hbox 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h
        exact h
      have hb1 : inBox b M d (x + step) = true := by
        have h := hbox 1 (by omega)
        simp only [Nat.one_mul] at h
        exact h
      have h0 := (inBox_iff b M hb d x).mp hb0
      have h1 := (inBox_iff b M hb d (x + step)).mp hb1
      have hxe := digits_eq_implies_eq b hb d (x + step) x h1.1 h0.1 hall_eq
      omega
  have hcoord : ∀ i, i < d →
      (t3 - t2) * (digitAt b (x + t1 * step) i * (M - digitAt b (x + t1 * step) i)) +
      (t2 - t1) * (digitAt b (x + t3 * step) i * (M - digitAt b (x + t3 * step) i)) <=
      (t3 - t1) * (digitAt b (x + t2 * step) i * (M - digitAt b (x + t2 * step) i)) ∧
      (digitAt b (x + step) i ≠ digitAt b x i →
       (t3 - t2) * (digitAt b (x + t1 * step) i * (M - digitAt b (x + t1 * step) i)) +
       (t2 - t1) * (digitAt b (x + t3 * step) i * (M - digitAt b (x + t3 * step) i)) <
       (t3 - t1) * (digitAt b (x + t2 * step) i * (M - digitAt b (x + t2 * step) i))) := by
    intro i hi
    have h1 := ((inBox_iff b M hb d _).mp (hbox t1 (by omega))).2 i hi
    have h2 := ((inBox_iff b M hb d _).mp (hbox t2 (by omega))).2 i hi
    have h3 := ((inBox_iff b M hb d _).mp (hbox t3 (by omega))).2 i hi
    have l1 := hlin t1 (by omega) i hi
    have l2 := hlin t2 (by omega) i hi
    have l3 := hlin t3 (by omega) i hi
    let δ : Int := (digitAt b (x + step) i : Int) - (digitAt b x i : Int)
    have hident :
        (((t3 - t2) * (digitAt b (x + t1 * step) i * (M - digitAt b (x + t1 * step) i)) +
          (t2 - t1) * (digitAt b (x + t3 * step) i * (M - digitAt b (x + t3 * step) i)) : Nat) : Int) +
        ((t3 - t2 : Nat) : Int) * ((t2 - t1 : Nat) : Int) * ((t3 - t1 : Nat) : Int) * (δ * δ) =
        (((t3 - t1) * (digitAt b (x + t2 * step) i * (M - digitAt b (x + t2 * step) i)) : Nat) : Int) := by
      have s1 := Int.ofNat_sub h1
      have s2 := Int.ofNat_sub h2
      have s3 := Int.ofNat_sub h3
      have d12 := Int.ofNat_sub (by omega : t1 <= t2)
      have d23 := Int.ofNat_sub (by omega : t2 <= t3)
      have d13 := Int.ofNat_sub (by omega : t1 <= t3)
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          s1, s2, s3, d12, d23, d13]
      have e1 : (digitAt b (x + t1 * step) i : Int) = (digitAt b x i : Int) + (t1 : Int) * δ := by
        unfold δ
        omega
      have e2 : (digitAt b (x + t2 * step) i : Int) = (digitAt b x i : Int) + (t2 : Int) * δ := by
        unfold δ
        omega
      have e3 : (digitAt b (x + t3 * step) i : Int) = (digitAt b x i : Int) + (t3 : Int) * δ := by
        unfold δ
        omega
      rw [e1, e2, e3]
      grind
    have hcoeff_pos : (0 : Int) <
        ((t3 - t2 : Nat) : Int) * ((t2 - t1 : Nat) : Int) * ((t3 - t1 : Nat) : Int) := by
      have a1 : (0 : Int) < ((t3 - t2 : Nat) : Int) := by omega
      have a2 : (0 : Int) < ((t2 - t1 : Nat) : Int) := by omega
      have a3 : (0 : Int) < ((t3 - t1 : Nat) : Int) := by omega
      exact Int.mul_pos (Int.mul_pos a1 a2) a3
    have hδ_nn : (0 : Int) <= δ * δ := int_sq_nonneg δ
    constructor
    · have hp := Int.mul_nonneg (Int.le_of_lt hcoeff_pos) hδ_nn
      omega
    · intro hne
      have hnz : δ ≠ 0 := by
        unfold δ
        omega
      have hδ_pos : (1 : Int) <= δ * δ := int_sq_pos_of_ne_zero δ hnz
      have hp := Int.mul_pos hcoeff_pos (by omega : (0 : Int) < δ * δ)
      omega
  match hex_i0 with
  | ⟨i0, hi0, hne0⟩ =>
    have hlt_sum : ∀ n, (∀ i, i < n →
        (t3 - t2) * (digitAt b (x + t1 * step) i * (M - digitAt b (x + t1 * step) i)) +
        (t2 - t1) * (digitAt b (x + t3 * step) i * (M - digitAt b (x + t3 * step) i)) <=
        (t3 - t1) * (digitAt b (x + t2 * step) i * (M - digitAt b (x + t2 * step) i))) →
        ∀ j, j < n →
        (t3 - t2) * (digitAt b (x + t1 * step) j * (M - digitAt b (x + t1 * step) j)) +
        (t2 - t1) * (digitAt b (x + t3 * step) j * (M - digitAt b (x + t3 * step) j)) <
        (t3 - t1) * (digitAt b (x + t2 * step) j * (M - digitAt b (x + t2 * step) j)) →
        natFinSum (fun i =>
            (t3 - t2) * (digitAt b (x + t1 * step) i * (M - digitAt b (x + t1 * step) i)) +
            (t2 - t1) * (digitAt b (x + t3 * step) i * (M - digitAt b (x + t3 * step) i))) n <
        natFinSum (fun i =>
            (t3 - t1) * (digitAt b (x + t2 * step) i * (M - digitAt b (x + t2 * step) i))) n := by
      intro n
      induction n with
      | zero =>
        intro _ _ hj
        omega
      | succ q ih =>
        intro hle j hj hltj
        simp only [natFinSum]
        by_cases he : j = q
        · subst j
          have h1 := natFinSum_mono q (fun i hi => hle i (Nat.lt_succ_of_lt hi))
          omega
        · have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi)) j (by omega) hltj
          have h2 := hle q (Nat.lt_succ_self q)
          omega
    have hlt := hlt_sum d (fun i hi => (hcoord i hi).1) i0 hi0 ((hcoord i0 hi0).2 hne0)
    rw [natFinSum_add, natFinSum_mul_left, natFinSum_mul_left, natFinSum_mul_left] at hlt
    change (t3 - t2) * centeredParabola b M d (x + t1 * step) +
           (t2 - t1) * centeredParabola b M d (x + t3 * step) <
           (t3 - t1) * centeredParabola b M d (x + t2 * step) at hlt
    rw [heq1, heq2] at hlt
    have hadd : (t3 - t2) * centeredParabola b M d (x + t2 * step) +
                (t2 - t1) * centeredParabola b M d (x + t2 * step) =
                (t3 - t1) * centeredParabola b M d (x + t2 * step) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega

/-! ### Part 3: Top-`m` Sublist Pigeonhole & Universal 4x-Sharper Centered Rankin `(2m+1)`-AP-Free Theorem -/

def listSum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + listSum f l

theorem list_pigeonhole_3hits_of_gt2m (m : Nat) :
    ∀ (vals : List Nat) (S : List Nat),
      S.length = m → (∀ v, v ∈ vals → v ∈ S) → 2 * m < vals.length →
      ∃ i j k, i < j ∧ j < k ∧ k < vals.length ∧ vals[i]! = vals[j]! ∧ vals[j]! = vals[k]! := by
  intro vals S hS hmem hgt
  have hcount_le : ∀ (L : List Nat) (T : List Nat),
      (∀ v, v ∈ L → v ∈ T) → (∀ v, L.count v <= 2) → L.length <= 2 * T.length := by
    intro L T
    induction T generalizing L with
    | nil =>
      intro hsub _
      cases L with
      | nil => simp
      | cons a tl => exact absurd (hsub a (by simp)) (by simp)
    | cons h tl ih =>
      intro hsub hcnt
      let L' := L.filter (fun x => decide (x ≠ h))
      have hlen_split : L.length = L.count h + L'.length := by
        unfold L'
        clear ih hsub hcnt
        induction L with
        | nil => simp
        | cons a as iha =>
          by_cases he : a = h
          · subst he
            have hd : decide (a ≠ a) = false := by simp
            simp only [List.length_cons, List.count_cons, List.filter_cons, beq_self_eq_true,
                       hd, Bool.false_eq_true, ite_true, ite_false]
            omega
          · have hbeq : (a == h) = false := beq_false_of_ne he
            have hd : decide (a ≠ h) = true := decide_eq_true he
            simp only [List.length_cons, List.count_cons, List.filter_cons, hbeq, hd,
                       Bool.false_eq_true, ite_true, ite_false]
            omega
      have hsub' : ∀ v, v ∈ L' → v ∈ tl := by
        intro v hv
        unfold L' at hv
        rw [List.mem_filter] at hv
        have hne : v ≠ h := of_decide_eq_true hv.2
        have hmem_T := hsub v hv.1
        simp only [List.mem_cons] at hmem_T
        cases hmem_T with
        | inl he => exact absurd he hne
        | inr ht => exact ht
      have hcnt' : ∀ v, L'.count v <= 2 := by
        intro v
        unfold L'
        have hmono : ∀ (xs : List Nat) (p : Nat → Bool), (xs.filter p).count v <= xs.count v := by
          intro xs p
          induction xs with
          | nil => simp
          | cons a as iha =>
            simp only [List.filter_cons]
            split
            · simp only [List.count_cons]
              omega
            · simp only [List.count_cons]
              omega
        exact Nat.le_trans (hmono L _) (hcnt v)
      have iht := ih L' hsub' hcnt'
      have hch := hcnt h
      simp only [List.length_cons]
      omega
  have hex3 : ∃ v0, 3 <= vals.count v0 := by
    by_cases h : ∃ v0, 3 <= vals.count v0
    · exact h
    · exfalso
      have hle2 : ∀ v, vals.count v <= 2 := by
        intro v
        by_cases hc : 3 <= vals.count v
        · exact absurd ⟨v, hc⟩ h
        · omega
      have hle := hcount_le vals S hmem hle2
      omega
  have hget_zero : ∀ (a : Nat) (as : List Nat), (a :: as)[0]! = a := fun _ _ => rfl
  have hget_succ : ∀ (a : Nat) (as : List Nat) (i : Nat), (a :: as)[i + 1]! = as[i]! :=
    fun _ _ _ => rfl
  match hex3 with
  | ⟨v0, hc3⟩ =>
    have hex_idx : ∀ (xs : List Nat) (r : Nat), r <= xs.count v0 →
        (r = 1 → ∃ i, i < xs.length ∧ xs[i]! = v0) ∧
        (r = 2 → ∃ i j, i < j ∧ j < xs.length ∧ xs[i]! = v0 ∧ xs[j]! = v0) ∧
        (r = 3 → ∃ i j k, i < j ∧ j < k ∧ k < xs.length ∧
            xs[i]! = v0 ∧ xs[j]! = v0 ∧ xs[k]! = v0) := by
      intro xs
      induction xs with
      | nil =>
        intro r hr
        simp at hr
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
      | cons a as iha =>
        intro r hr
        by_cases he : a = v0
        · subst he
          simp only [List.count_cons, beq_self_eq_true, ite_true] at hr
          refine ⟨fun _ => ⟨0, by simp, hget_zero a as⟩, ?_, ?_⟩
          · intro hr2
            subst hr2
            match (iha 1 (by omega)).1 rfl with
            | ⟨i, hi, hei⟩ =>
              refine ⟨0, i + 1, by omega, by simp only [List.length_cons]; omega,
                      hget_zero a as, ?_⟩
              rw [hget_succ]
              exact hei
          · intro hr3
            subst hr3
            match (iha 2 (by omega)).2.1 rfl with
            | ⟨i, j, hij, hj, hei, hej⟩ =>
              refine ⟨0, i + 1, j + 1, by omega, by omega,
                      by simp only [List.length_cons]; omega,
                      hget_zero a as, ?_, ?_⟩
              · rw [hget_succ]; exact hei
              · rw [hget_succ]; exact hej
        · have hbeq : (a == v0) = false := beq_false_of_ne he
          simp only [List.count_cons, hbeq, Bool.false_eq_true, ite_false] at hr
          refine ⟨?_, ?_, ?_⟩
          · intro hr1
            match (iha r (by omega)).1 hr1 with
            | ⟨i, hi, hei⟩ =>
              refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
              rw [hget_succ]
              exact hei
          · intro hr2
            match (iha r (by omega)).2.1 hr2 with
            | ⟨i, j, hij, hj, hei, hej⟩ =>
              refine ⟨i + 1, j + 1, by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
              · rw [hget_succ]; exact hei
              · rw [hget_succ]; exact hej
          · intro hr3
            match (iha r (by omega)).2.2 hr3 with
            | ⟨i, j, k, hij, hjk, hk, hei, hej, hek⟩ =>
              refine ⟨i + 1, j + 1, k + 1, by omega, by omega,
                      by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
              · rw [hget_succ]; exact hei
              · rw [hget_succ]; exact hej
              · rw [hget_succ]; exact hek
    match (hex_idx vals 3 hc3).2.2 rfl with
    | ⟨i, j, k, hij, hjk, hk, ei, ej, ek⟩ =>
      exact ⟨i, j, k, hij, hjk, hk, by rw [ei, ej], by rw [ej, ek]⟩

/-- Top-`m` sublist pigeonhole on `{0 .. K - 1}`: replace a minimum element of `L` with `q`
    whenever `listSum f L < m * f q`. -/
theorem top_m_sublist_pigeonhole_clean (f : Nat → Nat) :
    ∀ K m, m <= K →
      ∃ L : List Nat, L.length = m ∧ L.Nodup ∧ (∀ R, R ∈ L → R < K) ∧
        m * natFinSum f K <= K * listSum f L := by
  intro K
  induction K with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h, by simp [natFinSum, listSum]⟩
  | succ q ih =>
    intro m hm
    by_cases hmq : m = q + 1
    · subst hmq
      refine ⟨List.range (q + 1), List.length_range, List.nodup_range,
              fun R hR => List.mem_range.mp hR, ?_⟩
      have hls : ∀ n, listSum f (List.range n) = natFinSum f n := by
        intro n
        induction n with
        | zero => rfl
        | succ t iht =>
          rw [List.range_succ]
          have happ : ∀ (l1 l2 : List Nat),
              listSum f (l1 ++ l2) = listSum f l1 + listSum f l2 := by
            intro l1 l2
            induction l1 with
            | nil => simp [listSum]
            | cons a as iha =>
              simp [listSum, iha]
              omega
          rw [happ, iht]
          simp [listSum, natFinSum]
      rw [hls]
      exact Nat.le_refl _
    · by_cases hm0 : m = 0
      · subst hm0
        exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h, by simp [listSum]⟩
      · match ih m (by omega) with
        | ⟨L, hlen, hnodup, hlt, hsum⟩ =>
          by_cases hcmp : m * f q <= listSum f L
          · refine ⟨L, hlen, hnodup, fun R hR => Nat.lt_succ_of_lt (hlt R hR), ?_⟩
            simp only [natFinSum]
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
            omega
          · have hmin : ∀ (xs : List Nat), xs ≠ [] →
                ∃ a, a ∈ xs ∧ xs.length * f a <= listSum f xs := by
              intro xs
              induction xs with
              | nil =>
                intro h
                exact absurd rfl h
              | cons b bs ihb =>
                intro _
                cases bs with
                | nil => exact ⟨b, by simp, by simp [listSum]⟩
                | cons c cs =>
                  let tail := c :: cs
                  match ihb (by simp) with
                  | ⟨a, ha, hla⟩ =>
                    change a ∈ tail at ha
                    change tail.length * f a <= listSum f tail at hla
                    by_cases hbc : f b <= f a
                    · refine ⟨b, by simp, ?_⟩
                      change (tail.length + 1) * f b <= f b + listSum f tail
                      have h1 := Nat.mul_le_mul_left tail.length hbc
                      rw [Nat.add_mul, Nat.one_mul]
                      omega
                    · refine ⟨a, List.mem_cons_of_mem b ha, ?_⟩
                      change (tail.length + 1) * f a <= f b + listSum f tail
                      rw [Nat.add_mul, Nat.one_mul]
                      omega
            match hmin L (by intro h; rw [h] at hlen; simp at hlen; omega) with
            | ⟨a, ha, hfa⟩ =>
              let L' := q :: L.erase a
              have hlen_er : (L.erase a).length + 1 = L.length := by
                have h := List.length_erase_of_mem ha
                omega
              have hsub_er : ∀ R, R ∈ L.erase a → R ∈ L :=
                fun R hR => List.mem_of_mem_erase hR
              have hnd_er : (L.erase a).Nodup := hnodup.erase a
              have hq_not_er : q ∉ L.erase a := fun hq => by
                have h := hlt q (hsub_er q hq)
                omega
              have hsum_er : listSum f (L.erase a) + f a = listSum f L := by
                clear hq_not_er hnd_er hsub_er hlen_er hfa hcmp hsum hlt hnodup hlen
                induction L with
                | nil => simp at ha
                | cons b bs ihb =>
                  by_cases hab : b = a
                  · subst hab
                    simp [List.erase_cons_head, listSum]
                    omega
                  · have hne : ¬(b == a) = true := by simp [hab]
                    have ha' : a ∈ bs := by
                      simp only [List.mem_cons] at ha
                      cases ha with
                      | inl h => exact absurd h.symm hab
                      | inr h => exact h
                    rw [List.erase_cons_tail hne]
                    simp only [listSum]
                    have hrec := ihb ha'
                    omega
              refine ⟨L', by unfold L'; simp; omega,
                      List.nodup_cons.mpr ⟨hq_not_er, hnd_er⟩, ?_, ?_⟩
              · intro R hR
                unfold L' at hR
                simp only [List.mem_cons] at hR
                cases hR with
                | inl h => omega
                | inr h => exact Nat.lt_succ_of_lt (hlt R (hsub_er R h))
              · have hfa_le : m * f a <= listSum f L := by
                  rw [← hlen]
                  exact hfa
                have hfa_lt : f a <= f q := by
                  by_cases hle : f a <= f q
                  · exact hle
                  · exfalso
                    have hmul := Nat.mul_le_mul_left m (by omega : f q <= f a)
                    omega
                have hL'_sum : listSum f L' + f a = listSum f L + f q := by
                  unfold L'
                  simp only [listSum]
                  omega
                have hdiff : listSum f L' = listSum f L + (f q - f a) := by omega
                have hq1_ge : m * (f q - f a) <= (q + 1) * (f q - f a) :=
                  Nat.mul_le_mul_right _ hm
                have hsplit_q : m * f a + m * (f q - f a) = m * f q := by
                  rw [← Nat.mul_add, Nat.add_sub_of_le hfa_lt]
                have hLHS : m * natFinSum f (q + 1) = m * natFinSum f q + m * f q := by
                  simp only [natFinSum]
                  exact Nat.mul_add m (natFinSum f q) (f q)
                have hRHS : (q + 1) * listSum f L' =
                    q * listSum f L + listSum f L + (q + 1) * (f q - f a) := by
                  rw [hdiff]
                  grind
                omega

/-- Top-`m` sublist pigeonhole on `{0 .. K - 1}` (original headline name, proved via
    `top_m_sublist_pigeonhole_clean`). -/
theorem top_m_sublist_pigeonhole (f : Nat → Nat) :
    ∀ K m, m <= K →
      ∃ L : List Nat, L.length = m ∧ L.Nodup ∧ (∀ R, R ∈ L → R < K) ∧
        m * natFinSum f K <= K * listSum f L :=
  top_m_sublist_pigeonhole_clean f

def IsKAPFreeInt (N k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + (k - 1) * d < N → (∀ t, t < k → A (x + t * d) = true) → False

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

/-- **MAIN THEOREM 3 (UNIVERSAL 4x-SHARPER CENTERED-PARABOLA RANKIN `(2m + 1)`-AP-FREE LAW FOR ALL `m, d, M >= 1`)**:
    For every `d, M, m` with `1 <= m <= d * (M^2 / 4) + 1`, there exists a `(2*m + 1)`-AP-free
    integer subset `A ⊆ {0 .. (2*M + 1)^d - 1}` (base `2*M + 1` suffices for all `k = 2*m + 1`) with:
      `(d * (M * M / 4) + 1) * |A| >= m * (M + 1)^d`. -/
theorem centered_rankin_mshell_4x_sharper_allk (d M m : Nat) (hm1 : 1 <= m)
    (hmK : m <= d * (M * M / 4) + 1) :
    ∃ A : Nat → Bool,
      IsKAPFreeInt ((2 * M + 1) ^ d) (2 * m + 1) A ∧
      m * (M + 1) ^ d <= (d * (M * M / 4) + 1) * cardInt ((2 * M + 1) ^ d) A := by
  have _ := hm1
  let b := 2 * M + 1
  let N := b ^ d
  let K := d * (M * M / 4) + 1
  let shellSize : Nat → Nat := fun R =>
    natFinSum (fun x => if inBox b M d x && decide (centeredParabola b M d x = R) then 1 else 0) N
  have hsum_eq : natFinSum shellSize K = (M + 1) ^ d := by
    unfold shellSize
    rw [natFinSum_swap]
    have hx : ∀ x, x < N →
        natFinSum (fun R =>
            if inBox b M d x && decide (centeredParabola b M d x = R) then 1 else 0) K =
        if inBox b M d x then 1 else 0 := by
      intro x _
      cases hbx : inBox b M d x
      · simp only [Bool.false_and]
        exact natFinSum_zero K
      · have ⟨_, hall⟩ := (inBox_iff b M (by omega) d x).mp hbx
        have hR_lt : centeredParabola b M d x < K := by
          have hle := centeredParabola_le b M d x hall
          omega
        have hc : ∀ R, R < K →
            (if true && decide (centeredParabola b M d x = R) then 1 else 0) =
            if R = centeredParabola b M d x then 1 else 0 := by
          intro R _
          by_cases heq : R = centeredParabola b M d x <;> simp [heq, eq_comm]
        rw [natFinSum_congr K hc,
            natFinSum_indicator (fun _ => 1) (centeredParabola b M d x) K hR_lt]
        simp
    rw [natFinSum_congr N hx]
    exact box_card_eq b M (by omega) d
  match top_m_sublist_pigeonhole_clean shellSize K m hmK with
  | ⟨L, hlen, hnodup, _, hge⟩ =>
    rw [hsum_eq] at hge
    let A : Nat → Bool := fun x => inBox b M d x && L.contains (centeredParabola b M d x)
    have hcard_A : cardInt N A = listSum shellSize L := by
      unfold cardInt A
      have hind_L : ∀ (xs : List Nat), xs.Nodup →
          natFinSum (fun x =>
              if inBox b M d x && xs.contains (centeredParabola b M d x) then 1 else 0) N =
          listSum shellSize xs := by
        intro xs
        induction xs with
        | nil =>
          intro _
          simp [listSum, natFinSum_zero]
        | cons r rs ihr =>
          intro hnd
          have ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd
          simp only [listSum]
          rw [← ihr hnd_rs]
          unfold shellSize
          rw [← natFinSum_add]
          apply natFinSum_congr N
          intro x _
          cases hbx : inBox b M d x
          · simp
          · simp only [Bool.true_and, List.contains_cons]
            by_cases he : centeredParabola b M d x = r
            · subst he
              simp [hr_not]
            · simp [he]
      exact hind_L L hnodup
    rw [← hcard_A] at hge
    refine ⟨A, ?_, hge⟩
    intro x step hstep _ hall
    let vals : List Nat :=
      (List.range (2 * m + 1)).map (fun t => centeredParabola b M d (x + t * step))
    have hvals_len : vals.length = 2 * m + 1 := by simp [vals]
    have hvals_mem : ∀ v, v ∈ vals → v ∈ L := by
      intro v hv
      unfold vals at hv
      rw [List.mem_map] at hv
      match hv with
      | ⟨t, ht, hv_eq⟩ =>
        have ht_lt : t < 2 * m + 1 := List.mem_range.mp ht
        have hAt := hall t ht_lt
        unfold A at hAt
        have ⟨_, hcon⟩ := (Bool.and_eq_true _ _).mp hAt
        rw [← hv_eq]
        exact List.contains_iff_mem.mp hcon
    have hbox_all : ∀ t, t < 2 * m + 1 → inBox b M d (x + t * step) = true := by
      intro t ht
      have hAt := hall t ht
      unfold A at hAt
      exact ((Bool.and_eq_true _ _).mp hAt).1
    match list_pigeonhole_3hits_of_gt2m m vals L hlen hvals_mem (by omega) with
    | ⟨t1, t2, t3, h12, h23, h3lt, e12, e23⟩ =>
      have ht3k : t3 < 2 * m + 1 := by omega
      have hget : ∀ t, t < 2 * m + 1 → vals[t]! = centeredParabola b M d (x + t * step) := by
        intro t ht
        unfold vals
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
        rfl
      rw [hget t1 (by omega), hget t2 (by omega)] at e12
      rw [hget t2 (by omega), hget t3 ht3k] at e23
      exact centered_parabola_at_most_2_hits b M d x step (2 * m + 1) t1 t2 t3
        (by omega) hstep h12 h23 ht3k hbox_all e12 e23.symm

/-- **MAIN THEOREM 4 (EXACT UNIVERSAL EVEN-`k` COROLLARY `k = 2*m + 2`)**: -/
theorem centered_rankin_even_k_corollary (d M m : Nat) (hm1 : 1 <= m)
    (hmK : m <= d * (M * M / 4) + 1) :
    ∃ A : Nat → Bool,
      IsKAPFreeInt ((2 * M + 1) ^ d) (2 * m + 2) A ∧
      m * (M + 1) ^ d <= (d * (M * M / 4) + 1) * cardInt ((2 * M + 1) ^ d) A := by
  match centered_rankin_mshell_4x_sharper_allk d M m hm1 hmK with
  | ⟨A, hfree, hcard⟩ =>
    refine ⟨A, ?_, hcard⟩
    intro x step hstep hlt hall
    have hle : (2 * m + 1 - 1) * step <= (2 * m + 2 - 1) * step :=
      Nat.mul_le_mul_right step (by omega)
    exact hfree x step hstep (by omega) (fun t ht => hall t (by omega))

end Erdos142.M13M14M39M40CenteredRankin
