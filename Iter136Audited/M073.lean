set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M073 — Centered-Parabola Behrend Lower Bound & Positive-Weight Ellipsoid 3-AP-Freeness

- **Original atlas filename:** `S5_Behrend_ConvexBarrier_Core.lean`
- **Namespace:** `Erdos142.S5BehrendConvexBarrier`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4 tactic and syntax errors (a looping `simp` step in
`natFinSum_base_split`, mismatched `natFinSum_swap` base case, single-line
`have ... := by ...; ...` scoping errors, over-unfolding of `inBox` and `natFinSum`,
`omega` goals missing explicit distributivity/commutativity rewrites, and `grind`
failures on quadratic integer inequalities). No mathematical defects were found in any
of the 18 original theorem statements. All 18 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core.

**Exact formal boundary:** This module machine-checks (1) base-`b` finite-sum
splitting, box cardinality `(M + 1)^d`, digit uniqueness, and zero-carry coordinatewise
3-AP preservation on `{0, ..., M}^d` embedded in `{0, ..., b^d - 1}` whenever
`2 * M < b`; (2) the exact shell bound `centeredParabola b M d x <= d * (M * M / 4)`
and strict discrete concavity of `G(x) = ∑_{i < d} digit_i(x) * (M - digit_i(x))`,
forcing every level set to be 3-AP-free; (3) the unconditional integer centered-parabola
Behrend lower bound `(M + 1)^d <= (d * (M * M / 4) + 1) * |A|` for an explicit 3-AP-free
subset `A ⊆ {0, ..., (2 * M + 1)^d - 1}` (an exact factor-of-4 shell-count reduction
relative to the uncentered sphere denominator `d * M^2 + 1`); and (4) strict
3-AP-freeness of every positive-weight ellipsoid shell `{x : ∑_{i < d} w_i * x_i^2 = R}`
for arbitrary positive weights `w_i > 0`. Real-analytic parameter optimization yielding
`N * exp(-c * sqrt(log N))` is external to this Lean file.
-/

namespace Erdos142.S5BehrendConvexBarrier

/-! ### Part 1: Finite Sums, Base-`b` Digit Arithmetic & No-Carry Embedding -/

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

private theorem natFinSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ k, natFinSum (fun i => c * f i) k = c * natFinSum f k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_mul_left c f k, Nat.mul_add]

private theorem natFinSum_lt_of_le_of_exists_lt {f g : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i <= g i) → (∃ j, j < k ∧ f j < g j) →
      natFinSum f k < natFinSum g k
  | 0, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hle, ⟨j, hj, hlt⟩ => by
    simp only [natFinSum]
    by_cases he : j = k
    · rw [he] at hlt
      have hsum := natFinSum_mono k (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have hsum := natFinSum_lt_of_le_of_exists_lt k
        (fun i hi => hle i (Nat.lt_succ_of_lt hi)) ⟨j, by omega, hlt⟩
      have hk := hle k (Nat.lt_succ_self k)
      omega

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

private theorem int_sq_pos_of_ne {x y : Int} (hne : x ≠ y) :
    1 <= (x - y) * (x - y) := by
  match Int.le_total 0 (x - y) with
  | Or.inl h =>
    have h1 : 1 <= x - y := by omega
    have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  | Or.inr h =>
    have hn : 1 <= -(x - y) := by omega
    have hm := Int.mul_le_mul hn hn (by omega) (by omega)
    have hre : (-(x - y)) * (-(x - y)) = (x - y) * (x - y) := by grind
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
    rfl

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
      · rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul hb).mp hdiv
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
        have hin : inBox b M (d + 1) (r + b * q) =
            (decide ((r + b * q) % b <= M) && inBox b M d ((r + b * q) / b)) := rfl
        have hm : (r + b * q) % b = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hd : (r + b * q) / b = q := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hin, hm, hd]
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
          simp [ht, h1', h2', Nat.add_mul, Nat.one_mul]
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
    have hdecomp : b * (x / b + z / b) + (x % b + z % b) =
        b * (2 * (y / b)) + 2 * (y % b) := by
      rw [Nat.mul_add]
      have h2y : b * (2 * (y / b)) = 2 * (b * (y / b)) := by rw [Nat.mul_left_comm]
      rw [h2y]
      omega
    have hmod_eq : x % b + z % b = 2 * (y % b) := by
      have h1 := congrArg (· % b) hdecomp
      rw [Nat.mul_add_mod, Nat.mul_add_mod] at h1
      have hL : (x % b + z % b) % b = x % b + z % b := Nat.mod_eq_of_lt (by omega)
      have hR : (2 * (y % b)) % b = 2 * (y % b) := Nat.mod_eq_of_lt (by omega)
      rw [hL, hR] at h1
      exact h1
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
    simp only [Nat.pow_zero] at hx hy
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

/-! ### Part 2: Exact Centered Parabola Shell `G(x) = ∑ x_i * (M - x_i)` & 4x-Sharper Behrend Bound -/

/-- Centered Parabola Shell Functional `G(x) = ∑_{i < d} digit_i(x) * (M - digit_i(x))` on `{0..M}^d`. -/
def centeredParabola (b M d x : Nat) : Nat :=
  natFinSum (fun i => digitAt b x i * (M - digitAt b x i)) d

theorem prod_sub_le_quarter_sq (M a : Nat) (ha : a <= M) : a * (M - a) <= M * M / 4 := by
  have h4 : 4 * (a * (M - a)) <= M * M := by
    have hi : ((4 * (a * (M - a)) : Nat) : Int) <= ((M * M : Nat) : Int) := by
      have hs : ((M - a : Nat) : Int) = (M : Int) - (a : Int) := Int.ofNat_sub ha
      have hsq : (0 : Int) <= (2 * (a : Int) - (M : Int)) * (2 * (a : Int) - (M : Int)) :=
        int_sq_nonneg _
      have hid : (M : Int) * (M : Int) - 4 * ((a : Int) * ((M : Int) - (a : Int))) =
          (2 * (a : Int) - (M : Int)) * (2 * (a : Int) - (M : Int)) := by grind
      push_cast
      rw [hs]
      omega
    omega
  omega

theorem centeredParabola_le (b M d x : Nat) (hall : ∀ i, i < d → digitAt b x i <= M) :
    centeredParabola b M d x <= d * (M * M / 4) := by
  unfold centeredParabola
  have hs := natFinSum_mono d (fun i hi => prod_sub_le_quarter_sq M (digitAt b x i) (hall i hi))
  rw [natFinSum_const] at hs
  exact hs

/-- **MAIN S5 THEOREM 1 (STRICT DISCRETE CONCAVITY OF CENTERED PARABOLA SHELLS)**:
    For ANY `x, y, z ∈ {0..M}^d` with coordinatewise `x_i + z_i = 2 * y_i`:
    if `centeredParabola x = centeredParabola y = centeredParabola z`, then `x_i = y_i = z_i` for ALL `i < d`. -/
theorem centered_parabola_strict_concave_3ap_free (b M d x y z : Nat)
    (hx : ∀ i, i < d → digitAt b x i <= M)
    (hy : ∀ i, i < d → digitAt b y i <= M)
    (hz : ∀ i, i < d → digitAt b z i <= M)
    (hap : ∀ i, i < d → digitAt b x i + digitAt b z i = 2 * digitAt b y i)
    (heq1 : centeredParabola b M d x = centeredParabola b M d y)
    (heq2 : centeredParabola b M d z = centeredParabola b M d y) :
    ∀ i, i < d → digitAt b x i = digitAt b y i := by
  have hpt : ∀ i, i < d →
      digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) <=
      2 * (digitAt b y i * (M - digitAt b y i)) := by
    intro i hi
    have hxi := hx i hi
    have hyi := hy i hi
    have hzi := hz i hi
    have hapi := hap i hi
    have hi_le : ((digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) : Nat) : Int) <=
                 ((2 * (digitAt b y i * (M - digitAt b y i)) : Nat) : Int) := by
      have sx := Int.ofNat_sub hxi
      have sy := Int.ofNat_sub hyi
      have sz := Int.ofNat_sub hzi
      have hsq : (0 : Int) <=
          ((digitAt b x i : Int) - (digitAt b y i : Int)) *
          ((digitAt b x i : Int) - (digitAt b y i : Int)) := int_sq_nonneg _
      have hapi_int : (digitAt b x i : Int) + (digitAt b z i : Int) = 2 * (digitAt b y i : Int) := by
        omega
      have hid : 2 * ((digitAt b y i : Int) * ((M : Int) - (digitAt b y i : Int))) -
          ((digitAt b x i : Int) * ((M : Int) - (digitAt b x i : Int)) +
           (digitAt b z i : Int) * ((M : Int) - (digitAt b z i : Int))) =
          2 * (((digitAt b x i : Int) - (digitAt b y i : Int)) *
               ((digitAt b x i : Int) - (digitAt b y i : Int))) := by grind
      push_cast
      rw [sx, sy, sz]
      omega
    omega
  have hstrict : ∀ i, i < d → digitAt b x i ≠ digitAt b y i →
      digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) <
      2 * (digitAt b y i * (M - digitAt b y i)) := by
    intro i hi hne
    have hxi := hx i hi
    have hyi := hy i hi
    have hzi := hz i hi
    have hapi := hap i hi
    have hi_lt : ((digitAt b x i * (M - digitAt b x i) + digitAt b z i * (M - digitAt b z i) : Nat) : Int) <
                 ((2 * (digitAt b y i * (M - digitAt b y i)) : Nat) : Int) := by
      have sx := Int.ofNat_sub hxi
      have sy := Int.ofNat_sub hyi
      have sz := Int.ofNat_sub hzi
      have hne_int : (digitAt b x i : Int) ≠ (digitAt b y i : Int) := by omega
      have hpos : (1 : Int) <=
          ((digitAt b x i : Int) - (digitAt b y i : Int)) *
          ((digitAt b x i : Int) - (digitAt b y i : Int)) := int_sq_pos_of_ne hne_int
      have hapi_int : (digitAt b x i : Int) + (digitAt b z i : Int) = 2 * (digitAt b y i : Int) := by
        omega
      have hid : 2 * ((digitAt b y i : Int) * ((M : Int) - (digitAt b y i : Int))) -
          ((digitAt b x i : Int) * ((M : Int) - (digitAt b x i : Int)) +
           (digitAt b z i : Int) * ((M : Int) - (digitAt b z i : Int))) =
          2 * (((digitAt b x i : Int) - (digitAt b y i : Int)) *
               ((digitAt b x i : Int) - (digitAt b y i : Int))) := by grind
      push_cast
      rw [sx, sy, sz]
      omega
    omega
  intro i0 hi0
  by_cases heq : digitAt b x i0 = digitAt b y i0
  · exact heq
  · exfalso
    have hlt := natFinSum_lt_of_le_of_exists_lt d hpt ⟨i0, hi0, hstrict i0 hi0 heq⟩
    rw [natFinSum_add, natFinSum_mul_left] at hlt
    unfold centeredParabola at heq1 heq2
    omega

def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z, x < N → y < N → z < N → A x = true → A y = true → A z = true → x + z = 2 * y → x = y

def cardInt (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

theorem nat_pigeonhole_max (f : Nat → Nat) :
    ∀ K, 0 < K → ∃ R, R < K ∧ natFinSum f K <= K * f R
  | 0, h => absurd h (Nat.not_lt_zero 0)
  | 1, _ => ⟨0, by omega, by simp [natFinSum]⟩
  | K + 2, _ => by
    match nat_pigeonhole_max f (K + 1) (by omega) with
    | ⟨R0, hR0, hle0⟩ =>
      have hstep : natFinSum f (K + 2) = natFinSum f (K + 1) + f (K + 1) := rfl
      by_cases hcmp : f R0 <= f (K + 1)
      · refine ⟨K + 1, by omega, ?_⟩
        rw [hstep, Nat.succ_mul (K + 1)]
        have hm := Nat.mul_le_mul_left (K + 1) hcmp
        omega
      · refine ⟨R0, by omega, ?_⟩
        rw [hstep, Nat.succ_mul (K + 1)]
        omega

/-- **MAIN S5 THEOREM 2 (EXACT 4x-SHARPER CENTERED PARABOLA INTEGER BEHREND BOUND)**:
    For EVERY `d` and `M`, on `{0 .. (2*M + 1)^d - 1}` there EXISTS a 3-AP-free subset `A` with:
      `(d * (M * M / 4) + 1) * |A| >= (M + 1)^d`. -/
theorem s5_centered_behrend_4x_sharper_integer_lb (d M : Nat) :
    ∃ A : Nat → Bool,
      Is3APFreeInt ((2 * M + 1) ^ d) A ∧
      (M + 1) ^ d <= (d * (M * M / 4) + 1) * cardInt ((2 * M + 1) ^ d) A := by
  let b := 2 * M + 1
  let N := b ^ d
  let K := d * (M * M / 4) + 1
  let shellSet : Nat → Nat → Bool := fun R x => inBox b M d x && decide (centeredParabola b M d x = R)
  let shellSize : Nat → Nat := fun R => cardInt N (shellSet R)
  have hsum_eq : natFinSum shellSize K = (M + 1) ^ d := by
    unfold shellSize cardInt
    rw [natFinSum_swap]
    have hx : ∀ x, x < N →
        natFinSum (fun R => if shellSet R x then 1 else 0) K = if inBox b M d x then 1 else 0 := by
      intro x _
      cases hbx : inBox b M d x
      · unfold shellSet
        simp only [hbx, Bool.false_and]
        exact natFinSum_zero K
      · have ⟨_, hall⟩ := (inBox_iff b M (by omega) d x).mp hbx
        have hR_lt : centeredParabola b M d x < K := by
          have hle := centeredParabola_le b M d x hall
          omega
        have hc : ∀ R, R < K →
            (if shellSet R x then 1 else 0) =
            if R = centeredParabola b M d x then 1 else 0 := by
          intro R _
          unfold shellSet
          simp only [hbx, Bool.true_and]
          by_cases heq : R = centeredParabola b M d x <;> simp [heq, eq_comm]
        rw [natFinSum_congr K hc, natFinSum_indicator (fun _ => 1) (centeredParabola b M d x) K hR_lt]
        simp
    rw [natFinSum_congr N hx]
    exact box_card_eq b M (by omega) d
  match nat_pigeonhole_max shellSize K (by omega) with
  | ⟨R0, _, hle⟩ =>
    rw [hsum_eq] at hle
    refine ⟨shellSet R0, ?_, hle⟩
    intro x y z _ _ _ hx hy hz hap
    unfold shellSet at hx hy hz
    have ⟨hbx, hRx⟩ := (Bool.and_eq_true _ _).mp hx
    have ⟨hby, hRy⟩ := (Bool.and_eq_true _ _).mp hy
    have ⟨hbz, hRz⟩ := (Bool.and_eq_true _ _).mp hz
    have ⟨hx_lt, hx_dig⟩ := (inBox_iff b M (by omega) d x).mp hbx
    have ⟨hy_lt, hy_dig⟩ := (inBox_iff b M (by omega) d y).mp hby
    have ⟨_, hz_dig⟩ := (inBox_iff b M (by omega) d z).mp hbz
    have hdig_ap := noCarry_3ap_digits b M (by omega) d x y z hbx hby hbz hap
    have hdig_eq := centered_parabola_strict_concave_3ap_free b M d x y z hx_dig hy_dig hz_dig hdig_ap
      (by rw [of_decide_eq_true hRx, of_decide_eq_true hRy])
      (by rw [of_decide_eq_true hRz, of_decide_eq_true hRy])
    exact digits_eq_implies_eq b (by omega) d x y hx_lt hy_lt hdig_eq

/-! ### Part 3: Universal Weighted-Ellipsoid 3-AP-Free Theorem -/

def weightedQuad (w : Nat → Nat) (d : Nat) (x : Nat → Nat) : Nat :=
  natFinSum (fun i => w i * (x i * x i)) d

/-- **MAIN S5 THEOREM 3 (UNIVERSAL POSITIVE-WEIGHT ELLIPSOID 3-AP-FREE THEOREM)**:
    For ANY positive weights `w i > 0` (`i < d`), EVERY ellipsoid shell `{x : ∑ w_i x_i^2 = R}` is strictly 3-AP-free. -/
theorem s5_weighted_ellipsoid_3ap_free (w : Nat → Nat) (d : Nat) (hw : ∀ i, i < d → 0 < w i)
    (x y z : Nat → Nat) (hap : ∀ i, i < d → x i + z i = 2 * y i)
    (h1 : weightedQuad w d x = weightedQuad w d y)
    (h2 : weightedQuad w d z = weightedQuad w d y) :
    ∀ i, i < d → x i = y i := by
  have hpt : ∀ i, i < d → 2 * (w i * (y i * y i)) <= w i * (x i * x i) + w i * (z i * z i) := by
    intro i hi
    have hapi := hap i hi
    have hle : ((2 * (y i * y i) : Nat) : Int) <= ((x i * x i + z i * z i : Nat) : Int) := by
      have hsq : (0 : Int) <= ((x i : Int) - (y i : Int)) * ((x i : Int) - (y i : Int)) :=
        int_sq_nonneg _
      have hapi_int : (x i : Int) + (z i : Int) = 2 * (y i : Int) := by omega
      have hid : ((x i : Int) * (x i : Int) + (z i : Int) * (z i : Int)) -
          2 * ((y i : Int) * (y i : Int)) =
          2 * (((x i : Int) - (y i : Int)) * ((x i : Int) - (y i : Int))) := by grind
      push_cast
      omega
    have hnat : 2 * (y i * y i) <= x i * x i + z i * z i := by omega
    have hm := Nat.mul_le_mul_left (w i) hnat
    rw [Nat.mul_add, Nat.mul_left_comm] at hm
    exact hm
  have hstrict : ∀ i, i < d → x i ≠ y i →
      2 * (w i * (y i * y i)) < w i * (x i * x i) + w i * (z i * z i) := by
    intro i hi hne
    have hapi := hap i hi
    have hwi := hw i hi
    have hlt : ((2 * (y i * y i) : Nat) : Int) < ((x i * x i + z i * z i : Nat) : Int) := by
      have hne_int : (x i : Int) ≠ (y i : Int) := by omega
      have hpos : (1 : Int) <= ((x i : Int) - (y i : Int)) * ((x i : Int) - (y i : Int)) :=
        int_sq_pos_of_ne hne_int
      have hapi_int : (x i : Int) + (z i : Int) = 2 * (y i : Int) := by omega
      have hid : ((x i : Int) * (x i : Int) + (z i : Int) * (z i : Int)) -
          2 * ((y i : Int) * (y i : Int)) =
          2 * (((x i : Int) - (y i : Int)) * ((x i : Int) - (y i : Int))) := by grind
      push_cast
      omega
    have hnat : 2 * (y i * y i) < x i * x i + z i * z i := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hnat hwi
    rw [Nat.mul_add, Nat.mul_left_comm] at hm
    exact hm
  intro i0 hi0
  by_cases heq : x i0 = y i0
  · exact heq
  · exfalso
    have hlt := natFinSum_lt_of_le_of_exists_lt d hpt ⟨i0, hi0, hstrict i0 hi0 heq⟩
    rw [natFinSum_add, natFinSum_mul_left] at hlt
    unfold weightedQuad at h1 h2
    omega

end Erdos142.S5BehrendConvexBarrier
