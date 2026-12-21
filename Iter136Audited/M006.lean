set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M006 (`Erdos142.BSGCore`) — Audited Zero-Mathlib Lean 4.36.0

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
- **ORCID:** `0009-0006-8168-9648`
- **Provenance:** Forensic audit and Lean 4.36.0 compiler verification of Module M006
  (`Erdos142.BSGCore`). The original unedited extract failed Lean 4.36.0 compilation solely
  due to tactic and proof-script issues (`finSum_swap` zero case, `simp [ind]` unfolding
  inside lambdas, `induction N` capturing local hypotheses instead of using `finSum_zero`,
  and modular rewrite ordering); all 25 original theorem statements are mathematically true
  and verified verbatim below without weakening.
- **Audit Verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic Class:** `E_FormalizedKnown`
- **Honest Scope:** Formally proves five classical Balog-Szemerédi-Gowers /
  Sudakov-Szemerédi-Vu combinatorial inequalities over `Z / N Z` (popular-difference energy
  decomposition, common-neighbor Cauchy-Schwarz, bad-pair double-counting, 2-path quadruple
  representation lower bound, and good-difference cardinality bound), together with a
  strict-subset non-vacuity witness showing the support and 2-path hypotheses are jointly
  and nontrivially satisfiable. Does NOT formalize full BSG subset extraction or the Ruzsa
  triangle inequality, and does NOT resolve Erdős Problem #142, which remains open worldwide.
-/

namespace Erdos142.BSGCore

/-! ### Part 1: Self-Contained Finite Sums, Modular Shifts & Masked Cauchy-Schwarz -/

def ind (b : Bool) : Nat := if b then 1 else 0

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_zero : ∀ n, finSum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero n]

theorem finSum_congr {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i = g i) → finSum f n = finSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [finSum]
    rw [finSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_mono {f g : Nat → Nat} :
    ∀ n, (∀ i, i < n → f i <= g i) → finSum f n <= finSum g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [finSum]
    exact Nat.add_le_add
      (finSum_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem finSum_add (f g : Nat → Nat) :
    ∀ n, finSum (fun i => f i + g i) n = finSum f n + finSum g n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_add f g n]
    omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, finSum (fun i => c * f i) n = c * finSum f n
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_mul_left c f n, Nat.mul_add]

theorem finSum_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ n, finSum (fun i => f i * c) n = finSum f n * c
  | 0 => by simp [finSum]
  | n + 1 => by
    simp only [finSum]
    rw [finSum_mul_right c f n, Nat.add_mul]

theorem finSum_swap (F : Nat → Nat → Nat) :
    ∀ m n, finSum (fun i => finSum (fun j => F i j) n) m =
           finSum (fun j => finSum (fun i => F i j) m) n
  | 0, n => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, n => by
    simp only [finSum]
    rw [finSum_swap F m n, finSum_add (fun j => finSum (fun i => F i j) m) (fun j => F m j) n]

theorem nat_two_mul_le_sq_add (a b : Nat) : 2 * (a * b) <= a * a + b * b := by
  by_cases h : a <= b
  · have hd : b = a + (b - a) := by omega
    rw [hd]
    grind
  · have hd : a = b + (a - b) := by omega
    rw [hd]
    grind

/-- Exact Masked Cauchy-Schwarz over `Nat`:
    `(∑_{i<n} ind(A i) * f i)^2 <= (∑_{i<n} ind(A i)) * (∑_{i<n} ind(A i) * (f i)^2)`. -/
theorem masked_cross_le (A : Nat → Bool) (f : Nat → Nat) (fn : Nat) :
    ∀ n, 2 * fn * finSum (fun i => ind (A i) * f i) n <=
         finSum (fun i => ind (A i)) n * (fn * fn) +
         finSum (fun i => ind (A i) * (f i * f i)) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have ih := masked_cross_le A f fn n
    simp only [finSum]
    cases A n
    · have h0 : ind false = 0 := rfl
      rw [h0]
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ih
    · have h1 : ind true = 1 := rfl
      rw [h1]
      simp only [Nat.one_mul]
      have h2 := nat_two_mul_le_sq_add fn (f n)
      have hmul : 2 * fn * (finSum (fun i => ind (A i) * f i) n + f n) =
                  2 * fn * finSum (fun i => ind (A i) * f i) n + 2 * (fn * f n) := by grind
      have hrhs : (finSum (fun i => ind (A i)) n + 1) * (fn * fn) =
                  finSum (fun i => ind (A i)) n * (fn * fn) + fn * fn := by grind
      rw [hmul, hrhs]
      omega

theorem finSum_masked_sq_le (A : Nat → Bool) (f : Nat → Nat) :
    ∀ n, (finSum (fun i => ind (A i) * f i) n) * (finSum (fun i => ind (A i) * f i) n) <=
         finSum (fun i => ind (A i)) n * finSum (fun i => ind (A i) * (f i * f i)) n
  | 0 => by simp [finSum]
  | n + 1 => by
    have ih := finSum_masked_sq_le A f n
    simp only [finSum]
    cases A n
    · have h0 : ind false = 0 := rfl
      rw [h0]
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ih
    · have h1 : ind true = 1 := rfl
      rw [h1]
      simp only [Nat.one_mul]
      have hcr := masked_cross_le A f (f n) n
      have hl : (finSum (fun i => ind (A i) * f i) n + f n) *
                (finSum (fun i => ind (A i) * f i) n + f n) =
                finSum (fun i => ind (A i) * f i) n * finSum (fun i => ind (A i) * f i) n +
                2 * f n * finSum (fun i => ind (A i) * f i) n + f n * f n := by grind
      have hr : (finSum (fun i => ind (A i)) n + 1) *
                (finSum (fun i => ind (A i) * (f i * f i)) n + f n * f n) =
                finSum (fun i => ind (A i)) n * finSum (fun i => ind (A i) * (f i * f i)) n +
                finSum (fun i => ind (A i)) n * (f n * f n) +
                finSum (fun i => ind (A i) * (f i * f i)) n + f n * f n := by grind
      rw [hl, hr]
      omega

/-! ### Part 2: Exact Modular Shifts & Bijections on `Z / N Z` -/

def subMod (N x y : Nat) : Nat :=
  (x + (N - y % N)) % N

theorem finSum_shift_split (g : Nat → Nat) (N s : Nat) (hs : s <= N) :
    ∀ m, m <= N →
      finSum (fun x => g ((x + s) % N)) m =
        if m <= N - s then finSum (fun x => g (x + s)) m
        else finSum (fun x => g (x + s)) (N - s) + finSum g (m - (N - s))
  | 0, _ => by simp [finSum]
  | m + 1, hm => by
    have ih := finSum_shift_split g N s hs m (Nat.le_of_lt hm)
    simp only [finSum]
    rw [ih]
    by_cases h1 : m + 1 <= N - s
    · have h2 : m <= N - s := by omega
      have hlt : m + s < N := by omega
      simp only [h2, h1, ite_true, Nat.mod_eq_of_lt hlt]
    · by_cases h2 : m <= N - s
      · have heq : m = N - s := by omega
        have hmod : (m + s) % N = 0 := by
          have hms : m + s = N := by omega
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h2, ite_true, h1, ite_false]
        rw [hmod, hdiff, heq]
        simp only [finSum, Nat.zero_add]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m + s - N := by
          calc (m + s) % N = ((m + s - N) + N) % N := by congr 1; omega
            _ = (m + s - N) % N := Nat.add_mod_right _ N
            _ = m + s - N := Nat.mod_eq_of_lt hlt_d
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h2, h1, ite_false]
        rw [hmod, hdiff, hidx]
        simp only [finSum, Nat.add_assoc]

theorem finSum_add_shift (g : Nat → Nat) (s : Nat) :
    ∀ k, finSum g (s + k) = finSum g s + finSum (fun x => g (x + s)) k
  | 0 => by simp [finSum]
  | k + 1 => by
    have heq : s + (k + 1) = (s + k) + 1 := by omega
    rw [heq]
    simp only [finSum]
    rw [finSum_add_shift g s k, Nat.add_comm s k, Nat.add_assoc]

theorem finSum_mod_shift_eq (g : Nat → Nat) (N s : Nat) (hs : s <= N) :
    finSum (fun x => g ((x + s) % N)) N = finSum g N := by
  have h1 := finSum_shift_split g N s hs N (Nat.le_refl N)
  rw [h1]
  by_cases hs0 : s = 0
  · subst hs0
    simp [Nat.sub_zero]
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp only [hnot, ite_false]
    rw [hdiff]
    have h2 := finSum_add_shift g s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega

/-- Reversing `x ↦ N - 1 - x` on `{0, ..., N - 1}` preserves `finSum`. -/
theorem finSum_rev_aux (g : Nat → Nat) :
    ∀ m k, finSum (fun i => g (k + m - 1 - i)) m = finSum (fun i => g (k + i)) m
  | 0, _ => by simp [finSum]
  | m + 1, k => by
    have hshift : finSum (fun i => g (k + i)) (m + 1) = g k + finSum (fun i => g ((k + 1) + i)) m := by
      have h1 := finSum_add_shift (fun i => g (k + i)) 1 m
      have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [h1m] at h1
      rw [h1]
      simp only [finSum, Nat.zero_add, Nat.add_zero]
      have hc : ∀ i, i < m → g (k + (i + 1)) = g ((k + 1) + i) := by
        intro i _
        have heq : k + (i + 1) = (k + 1) + i := by omega
        rw [heq]
      rw [finSum_congr m hc]
    rw [hshift]
    simp only [finSum]
    have hlast : k + (m + 1) - 1 - m = k := by omega
    rw [hlast]
    have hcongr : ∀ i, i < m → g (k + (m + 1) - 1 - i) = g ((k + 1) + m - 1 - i) := by
      intro i _
      have heq : k + (m + 1) - 1 - i = (k + 1) + m - 1 - i := by omega
      rw [heq]
    rw [finSum_congr m hcongr, finSum_rev_aux g m (k + 1), Nat.add_comm]

/-- Modular subtraction re-indexing `z ↦ subMod N d z` preserves `finSum` on `{0, ..., N - 1}`. -/
theorem finSum_subMod_eq (g : Nat → Nat) (N d : Nat) (hN : 0 < N) :
    finSum (fun z => g (subMod N d z)) N = finSum g N := by
  have h1 : ∀ z, z < N → g (subMod N d z) = g ((d + 1 + (N - 1 - z)) % N) := by
    intro z hz
    unfold subMod
    rw [Nat.mod_eq_of_lt hz]
    have heq : d + (N - z) = d + 1 + (N - 1 - z) := by omega
    rw [heq]
  rw [finSum_congr N h1]
  have hrev := finSum_rev_aux (fun y => g ((d + 1 + y) % N)) N 0
  simp only [Nat.zero_add] at hrev
  rw [hrev]
  have hshift : ∀ y, y < N → g ((d + 1 + y) % N) = g ((y + (d + 1) % N) % N) := by
    intro y _
    congr 1
    calc (d + 1 + y) % N = (y + (d + 1)) % N := by rw [Nat.add_comm]
      _ = (y % N + (d + 1) % N) % N := Nat.add_mod y (d + 1) N
      _ = (y % N + ((d + 1) % N) % N) % N := by rw [Nat.mod_mod]
      _ = (y + (d + 1) % N) % N := (Nat.add_mod y ((d + 1) % N) N).symm
  rw [finSum_congr N hshift]
  exact finSum_mod_shift_eq g N ((d + 1) % N) (Nat.le_of_lt (Nat.mod_lt _ hN))

/-! ### Part 3: Popular-Difference Graph & BSG Theorem 1 (`bsg_popular_edges_lb`) -/

def setCard (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => ind (A x)) N

def repDiff (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun x => ind (A x) * ind (A ((x + d) % N))) N

def addEnergy (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun d => repDiff N A d * repDiff N A d) N

def popEdges (N : Nat) (A : Nat → Bool) (tau : Nat) : Nat :=
  finSum (fun d => if tau <= repDiff N A d then repDiff N A d else 0) N

theorem repDiff_le_card (N : Nat) (A : Nat → Bool) (d : Nat) :
    repDiff N A d <= setCard N A := by
  unfold repDiff setCard
  apply finSum_mono N
  intro x _
  cases A x <;> cases A ((x + d) % N) <;> simp [ind]

theorem sum_repDiff_eq_card_sq (N : Nat) (A : Nat → Bool) :
    finSum (fun d => repDiff N A d) N = setCard N A * setCard N A := by
  unfold repDiff setCard
  rw [finSum_swap]
  have hinner : ∀ x, x < N →
      finSum (fun d => ind (A x) * ind (A ((x + d) % N))) N =
      ind (A x) * finSum (fun y => ind (A y)) N := by
    intro x hx
    rw [finSum_mul_left]
    have hc : (fun d => ind (A ((x + d) % N))) = (fun d => ind (A ((d + x) % N))) := by
      funext d
      rw [Nat.add_comm x d]
    rw [hc, finSum_mod_shift_eq (fun y => ind (A y)) N x (Nat.le_of_lt hx)]
  rw [finSum_congr N hinner, finSum_mul_right]

/-- **BSG THEOREM 1 (Exact Popular-Difference Edge Lower Bound)**:
    `addEnergy N A <= tau * |A|^2 + |A| * popEdges N A tau`. -/
theorem bsg_popular_edges_lb (N : Nat) (A : Nat → Bool) (tau : Nat) :
    addEnergy N A <= tau * (setCard N A * setCard N A) + setCard N A * popEdges N A tau := by
  rw [← sum_repDiff_eq_card_sq N A]
  unfold addEnergy popEdges
  rw [← finSum_mul_left tau, ← finSum_mul_left (setCard N A), ← finSum_add]
  apply finSum_mono N
  intro d _
  by_cases hpop : tau <= repDiff N A d
  · simp only [hpop, ite_true]
    have hle := repDiff_le_card N A d
    have hm : repDiff N A d * repDiff N A d <= setCard N A * repDiff N A d :=
      Nat.mul_le_mul_right (repDiff N A d) hle
    omega
  · simp only [hpop, ite_false, Nat.mul_zero, Nat.add_zero]
    have hlt : repDiff N A d <= tau := by omega
    exact Nat.mul_le_mul_right (repDiff N A d) hlt

/-! ### Part 4: BSG Theorems 2 & 3 — Common-Neighbor Energy & SSV Bad-Pair Pruning -/

def degOut (N : Nat) (G : Nat → Nat → Bool) (z : Nat) : Nat :=
  finSum (fun y => ind (G z y)) N

def edgeCount (N : Nat) (G : Nat → Nat → Bool) : Nat :=
  finSum (fun z => degOut N G z) N

/-- Common out-neighbor / 2-path count `codeg_G(x, y) = #{z < N : G z x ∧ G z y}`. -/
def codeg (N : Nat) (G : Nat → Nat → Bool) (x y : Nat) : Nat :=
  finSum (fun z => ind (G z x) * ind (G z y)) N

def totalTwoPaths (N : Nat) (G : Nat → Nat → Bool) : Nat :=
  finSum (fun x => finSum (fun y => codeg N G x y) N) N

theorem totalTwoPaths_eq_sum_deg_sq (N : Nat) (G : Nat → Nat → Bool) :
    totalTwoPaths N G = finSum (fun z => degOut N G z * degOut N G z) N := by
  unfold totalTwoPaths codeg
  rw [finSum_swap]
  have hmid : ∀ x, x < N →
      finSum (fun y => finSum (fun z => ind (G z x) * ind (G z y)) N) N =
      finSum (fun z => ind (G z x) * degOut N G z) N := by
    intro x _
    rw [finSum_swap]
    apply finSum_congr N
    intro z _
    rw [finSum_mul_left]
    rfl
  rw [finSum_swap (fun y x => finSum (fun z => ind (G z x) * ind (G z y)) N)]
  rw [finSum_congr N hmid, finSum_swap]
  apply finSum_congr N
  intro z _
  rw [finSum_mul_right]
  rfl

/-- **BSG THEOREM 2 (Common-Neighbor Cauchy-Schwarz on Supported Graph `G ⊆ A × A`)**:
    `edgeCount N G ^ 2 <= setCard N A * totalTwoPaths N G`. -/
theorem bsg_common_neighbor_energy (N : Nat) (A : Nat → Bool) (G : Nat → Nat → Bool)
    (hsupp : ∀ z y, z < N → y < N → G z y = true → A z = true) :
    edgeCount N G * edgeCount N G <= setCard N A * totalTwoPaths N G := by
  rw [totalTwoPaths_eq_sum_deg_sq]
  have hdeg0 : ∀ z, z < N → A z = false → degOut N G z = 0 := by
    intro z hz haz
    unfold degOut
    have hzero : ∀ y, y < N → ind (G z y) = 0 := by
      intro y hy
      cases hg : G z y
      · rfl
      · have ha := hsupp z y hz hy hg
        rw [ha] at haz
        contradiction
    rw [finSum_congr N hzero, finSum_zero]
  have hmask1 : edgeCount N G = finSum (fun z => ind (A z) * degOut N G z) N := by
    unfold edgeCount
    apply finSum_congr N
    intro z hz
    cases haz : A z
    · simp only [ind, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      exact hdeg0 z hz haz
    · simp only [ind, ↓reduceIte, Nat.one_mul]
  have hmask2 : finSum (fun z => degOut N G z * degOut N G z) N =
                finSum (fun z => ind (A z) * (degOut N G z * degOut N G z)) N := by
    apply finSum_congr N
    intro z hz
    cases haz : A z
    · simp only [ind, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      rw [hdeg0 z hz haz]
    · simp only [ind, ↓reduceIte, Nat.one_mul]
  rw [hmask1, hmask2]
  exact finSum_masked_sq_le A (degOut N G) N

/-- Bad 2-paths inside neighborhoods: `(x, z, y)` with `G z x ∧ G z y ∧ codeg G x y < eta`. -/
def badPairsInNbr (N : Nat) (G : Nat → Nat → Bool) (eta z : Nat) : Nat :=
  finSum (fun x => finSum (fun y =>
    if codeg N G x y < eta then ind (G z x) * ind (G z y) else 0) N) N

def totalBadTwoPaths (N : Nat) (G : Nat → Nat → Bool) (eta : Nat) : Nat :=
  finSum (fun z => badPairsInNbr N G eta z) N

/-- **BSG THEOREM 3 (Exact Sudakov-Szemerédi-Vu Bad-Pair Double-Counting Bound)**:
    If `G` is supported on `A × A`, then
      `totalBadTwoPaths N G eta <= eta * (setCard N A * setCard N A)`. -/
theorem bsg_ssv_bad_pairs_bound (N : Nat) (A : Nat → Bool) (G : Nat → Nat → Bool) (eta : Nat)
    (hsupp : ∀ z x, z < N → x < N → G z x = true → A x = true) :
    totalBadTwoPaths N G eta <= eta * (setCard N A * setCard N A) := by
  unfold totalBadTwoPaths badPairsInNbr
  rw [finSum_swap]
  have hinner : ∀ x, x < N →
      finSum (fun z => finSum (fun y =>
        if codeg N G x y < eta then ind (G z x) * ind (G z y) else 0) N) N =
      finSum (fun y => if codeg N G x y < eta then codeg N G x y else 0) N := by
    intro x _
    rw [finSum_swap]
    apply finSum_congr N
    intro y _
    by_cases hlt : codeg N G x y < eta
    · simp only [hlt, ite_true]
      rfl
    · simp only [hlt, ite_false]
      exact finSum_zero N
  rw [finSum_congr N hinner]
  have hrhs : eta * (setCard N A * setCard N A) =
              finSum (fun x => finSum (fun y => eta * (ind (A x) * ind (A y))) N) N := by
    unfold setCard
    have h2 : ∀ x, x < N →
        finSum (fun y => eta * (ind (A x) * ind (A y))) N =
        eta * (ind (A x) * finSum (fun y => ind (A y)) N) := by
      intro x _
      rw [finSum_mul_left eta, finSum_mul_left (ind (A x))]
    rw [finSum_congr N h2, finSum_mul_left eta, finSum_mul_right]
  rw [hrhs]
  apply finSum_mono N
  intro x hx
  apply finSum_mono N
  intro y hy
  by_cases hlt : codeg N G x y < eta
  · simp only [hlt, ite_true]
    cases hax : A x
    · have hc0 : codeg N G x y = 0 := by
        unfold codeg
        have hz : ∀ z, z < N → ind (G z x) * ind (G z y) = 0 := by
          intro z hz
          cases hg : G z x
          · simp [ind]
          · have ha := hsupp z x hz hx hg
            rw [ha] at hax
            contradiction
        rw [finSum_congr N hz, finSum_zero]
      omega
    · cases hay : A y
      · have hc0 : codeg N G x y = 0 := by
          unfold codeg
          have hz : ∀ z, z < N → ind (G z x) * ind (G z y) = 0 := by
            intro z hz
            cases hg : G z y
            · simp [ind]
            · have ha := hsupp z y hz hy hg
              rw [ha] at hay
              contradiction
          rw [finSum_congr N hz, finSum_zero]
        omega
      · simp only [ind, ↓reduceIte, Nat.mul_one]
        omega
  · simp only [hlt, ite_false]
    exact Nat.zero_le _

/-! ### Part 5: BSG Theorems 4 & 5 — Popular 2-Paths & Quadruple Difference Bound -/

/-- Popular-difference graph on `Z / N Z`:
    `popGraph N A tau z x = true` iff `A z ∧ A x ∧ tau <= repDiff N A (subMod N x z)`. -/
def popGraph (N : Nat) (A : Nat → Bool) (tau z x : Nat) : Bool :=
  A z && A x && decide (tau <= repDiff N A (subMod N x z))

/-- Quadruple convolution count `Q_4(d) = ∑_{d1 < N} r_{A-A}(d1) * r_{A-A}((d - d1) % N)`. -/
def quadRepCount (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun d1 => repDiff N A d1 * repDiff N A (subMod N d d1)) N

/-- Exact total quadruple mass: `∑_{d < N} Q_4(d) = |A|^4`. -/
theorem sum_quadRepCount_eq_card_pow4 (N : Nat) (A : Nat → Bool) (hN : 0 < N) :
    finSum (fun d => quadRepCount N A d) N =
      (setCard N A * setCard N A) * (setCard N A * setCard N A) := by
  let _ := hN
  unfold quadRepCount
  rw [finSum_swap]
  have hinner : ∀ d1, d1 < N →
      finSum (fun d => repDiff N A d1 * repDiff N A (subMod N d d1)) N =
      repDiff N A d1 * (setCard N A * setCard N A) := by
    intro d1 hd1
    rw [finSum_mul_left]
    have hshift : ∀ d, d < N → repDiff N A (subMod N d d1) = repDiff N A ((d + (N - d1)) % N) := by
      intro d _
      unfold subMod
      rw [Nat.mod_eq_of_lt hd1]
    rw [finSum_congr N hshift, finSum_mod_shift_eq (repDiff N A) N (N - d1) (Nat.sub_le N d1)]
    rw [sum_repDiff_eq_card_sq]
  rw [finSum_congr N hinner, finSum_mul_right, sum_repDiff_eq_card_sq]

/-- Symmetry of difference representation counts:
    `repDiff N A (subMod N x z) = repDiff N A (subMod N z x)`. -/
theorem repDiff_subMod_symm (N : Nat) (A : Nat → Bool) (x z : Nat) (hN : 0 < N) (hx : x < N) (hz : z < N) :
    repDiff N A (subMod N x z) = repDiff N A (subMod N z x) := by
  unfold repDiff
  let s := subMod N x z
  have hs : s <= N := Nat.le_of_lt (Nat.mod_lt _ hN)
  have hinv : ∀ u, u < N →
      ind (A u) * ind (A ((u + subMod N x z) % N)) =
      ind (A (((u + s) % N + subMod N z x) % N)) * ind (A ((u + s) % N)) := by
    intro u hu
    have hround : ((u + s) % N + subMod N z x) % N = u := by
      unfold s subMod
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz]
      have hmod_ab : (u + (x + (N - z)) % N) % N = (u + (x + (N - z))) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod_ab, ← Nat.add_mod (u + (x + (N - z))) (z + (N - x)) N]
      have hre : u + (x + (N - z)) + (z + (N - x)) = u + 2 * N := by omega
      rw [hre]
      have h2n : (u + 2 * N) % N = u % N := by
        have h1 : u + 2 * N = (u + N) + N := by omega
        rw [h1, Nat.add_mod_right, Nat.add_mod_right]
      rw [h2n, Nat.mod_eq_of_lt hu]
    rw [hround]
  rw [finSum_congr N hinv]
  have hcomm : ∀ u, u < N →
      ind (A (((u + s) % N + subMod N z x) % N)) * ind (A ((u + s) % N)) =
      ind (A ((u + s) % N)) * ind (A (((u + s) % N + subMod N z x) % N)) := by
    intro u _
    exact Nat.mul_comm _ _
  rw [finSum_congr N hcomm]
  exact finSum_mod_shift_eq (fun y => ind (A y) * ind (A ((y + subMod N z x) % N))) N s hs

/-- Modular triangle identity: `subMod N (subMod N y x) (subMod N z x) = subMod N y z`. -/
theorem subMod_triangle (N x y z : Nat) (hN : 0 < N) (hx : x < N) (hy : y < N) (hz : z < N) :
    subMod N (subMod N y x) (subMod N z x) = subMod N y z := by
  unfold subMod
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz]
  have hmod : ((z + (N - x)) % N) % N = (z + (N - x)) % N := Nat.mod_mod _ _
  rw [hmod]
  have hlt1 : (z + (N - x)) % N < N := Nat.mod_lt _ hN
  have hsum : ((y + (N - x)) % N + (N - (z + (N - x)) % N) + z) % N = y := by
    have h1 : ((y + (N - x)) % N + (N - (z + (N - x)) % N) + z) % N =
              ((y + (N - x)) + (N - (z + (N - x)) % N) + z) % N := by
      have ha : (y + (N - x)) % N + (N - (z + (N - x)) % N) + z =
                (y + (N - x)) % N + ((N - (z + (N - x)) % N) + z) := by omega
      have hb : (y + (N - x)) + (N - (z + (N - x)) % N) + z =
                (y + (N - x)) + ((N - (z + (N - x)) % N) + z) := by omega
      rw [ha, hb, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (y + (N - x)) + (N - (z + (N - x)) % N) + z =
              y + ((z + (N - x)) + (N - (z + (N - x)) % N)) := by omega
    rw [h2]
    have h3 : ((z + (N - x)) + (N - (z + (N - x)) % N)) % N = 0 := by
      let r := (z + (N - x)) % N
      have hr : r < N := hlt1
      calc ((z + (N - x)) + (N - r)) % N
          = ((z + (N - x)) % N + (N - r) % N) % N := Nat.add_mod _ _ N
        _ = (r % N + (N - r) % N) % N := by rw [Nat.mod_eq_of_lt hr]
        _ = (r + (N - r)) % N := (Nat.add_mod r (N - r) N).symm
        _ = N % N := by congr 1; omega
        _ = 0 := Nat.mod_self N
    rw [Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  have hlt_lhs : ((y + (N - x)) % N + (N - (z + (N - x)) % N)) % N < N := Nat.mod_lt _ hN
  have hlt_rhs : (y + (N - z)) % N < N := Nat.mod_lt _ hN
  have hsum_r : ((y + (N - z)) % N + z) % N = y := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : y + (N - z) + z = y + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have hcancel : ∀ a b, a < N → b < N → (a + z) % N = (b + z) % N → a = b := by
    intro a b ha hb heq
    have hda : (a + z + (N - z)) % N = a := by
      have h2 : a + z + (N - z) = a + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hdb : (b + z + (N - z)) % N = b := by
      have h2 : b + z + (N - z) = b + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    rw [← hda, ← hdb, Nat.add_mod, heq, ← Nat.add_mod]
  apply hcancel _ _ hlt_lhs hlt_rhs
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, hsum_r]

/-- **BSG THEOREM 4 (Exact 2-Path Quadruple Representation Lower Bound)**:
    For ANY `x, y < N` with `d = subMod N y x`:
      `codeg N (popGraph N A tau) x y * (tau * tau) <= quadRepCount N A d`. -/
theorem bsg_2path_quad_lower_bound (N : Nat) (A : Nat → Bool) (tau x y : Nat)
    (hN : 0 < N) (hx : x < N) (hy : y < N) :
    codeg N (popGraph N A tau) x y * (tau * tau) <= quadRepCount N A (subMod N y x) := by
  unfold codeg quadRepCount
  rw [← finSum_mul_right (tau * tau)]
  have hreindex :
      finSum (fun d1 => repDiff N A d1 * repDiff N A (subMod N (subMod N y x) d1)) N =
      finSum (fun z => repDiff N A (subMod N z x) * repDiff N A (subMod N (subMod N y x) (subMod N z x))) N := by
    have hshift : ∀ z, z < N →
        repDiff N A (subMod N z x) * repDiff N A (subMod N (subMod N y x) (subMod N z x)) =
        repDiff N A ((z + (N - x)) % N) * repDiff N A (subMod N (subMod N y x) ((z + (N - x)) % N)) := by
      intro z _
      unfold subMod
      rw [Nat.mod_eq_of_lt hx]
    rw [finSum_congr N hshift]
    exact (finSum_mod_shift_eq (fun d1 => repDiff N A d1 * repDiff N A (subMod N (subMod N y x) d1))
            N (N - x) (Nat.sub_le N x)).symm
  rw [hreindex]
  apply finSum_mono N
  intro z hz
  rw [subMod_triangle N x y z hN hx hy hz]
  cases hzx : popGraph N A tau z x
  · simp [ind]
  · cases hzy : popGraph N A tau z y
    · simp [ind]
    · simp only [ind, ↓reduceIte, Nat.one_mul]
      unfold popGraph at hzx hzy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzx hzy
      have h1 : tau <= repDiff N A (subMod N z x) := by
        rw [← repDiff_subMod_symm N A x z hN hx hz]
        exact hzx.2
      have h2 : tau <= repDiff N A (subMod N y z) := hzy.2
      exact Nat.mul_le_mul h1 h2

/-- **BSG THEOREM 5 (MAIN BSG GOOD-DIFFERENCE CARDINALITY BOUND)**:
    If every `d < N` in `S` admits a pair `(x, y)` (`x, y < N`, `subMod N y x = d`) with
    at least `P` popular 2-paths (`P <= codeg N (popGraph N A tau) x y`), then:
      `setCard N S * (P * (tau * tau)) <= (|A|^2)^2 = |A|^4`. -/
theorem bsg_good_diff_set_bound (N : Nat) (A S : Nat → Bool) (tau P : Nat) (hN : 0 < N)
    (hgood : ∀ d, d < N → S d = true →
      ∃ x y, x < N ∧ y < N ∧ subMod N y x = d ∧ P <= codeg N (popGraph N A tau) x y) :
    setCard N S * (P * (tau * tau)) <=
      (setCard N A * setCard N A) * (setCard N A * setCard N A) := by
  rw [← sum_quadRepCount_eq_card_pow4 N A hN]
  unfold setCard
  rw [← finSum_mul_right (P * (tau * tau))]
  apply finSum_mono N
  intro d hd
  cases hsd : S d
  · simp [ind]
  · simp only [ind, ↓reduceIte, Nat.one_mul]
    match hgood d hd hsd with
    | ⟨x, y, hx, hy, hsub, hcodeg⟩ =>
      have h1 : P * (tau * tau) <= codeg N (popGraph N A tau) x y * (tau * tau) :=
        Nat.mul_le_mul_right (tau * tau) hcodeg
      have h2 := bsg_2path_quad_lower_bound N A tau x y hN hx hy
      rw [hsub] at h2
      exact Nat.le_trans h1 h2

/-! ### Part 6: Support & Non-Vacuity Witnesses -/

theorem popGraph_supp_left (N : Nat) (A : Nat → Bool) (tau z y : Nat)
    (h : popGraph N A tau z y = true) : A z = true := by
  unfold popGraph at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem popGraph_supp_right (N : Nat) (A : Nat → Bool) (tau z x : Nat)
    (h : popGraph N A tau z x = true) : A x = true := by
  unfold popGraph at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- Non-vacuity witness for BSG Theorems 2, 3, and 5: the strict subgroup `A = {0, 2} ⊂ Z / 4 Z`
    with `tau = 2`, `P = 2`, `S = {0, 2}` satisfies both support hypotheses of `popGraph`,
    satisfies `hgood` with positive parameters, and achieves equality `|S| * P * tau^2 = |A|^4 = 16`. -/
theorem nonvacuity_bsg_core :
    ∃ (N : Nat) (A S : Nat → Bool) (tau P : Nat),
      0 < N ∧ 0 < setCard N A ∧ setCard N A < N ∧ 0 < setCard N S ∧ 0 < tau ∧ 0 < P ∧
      (∀ z y, z < N → y < N → popGraph N A tau z y = true → A z = true) ∧
      (∀ z x, z < N → x < N → popGraph N A tau z x = true → A x = true) ∧
      (∀ d, d < N → S d = true →
        ∃ x y, x < N ∧ y < N ∧ subMod N y x = d ∧ P <= codeg N (popGraph N A tau) x y) ∧
      setCard N S * (P * (tau * tau)) =
        (setCard N A * setCard N A) * (setCard N A * setCard N A) := by
  let A : Nat → Bool := fun x => (x == 0) || (x == 2)
  refine ⟨4, A, A, 2, 2, by omega, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · show 0 < setCard 4 A
    decide
  · show setCard 4 A < 4
    decide
  · show 0 < setCard 4 A
    decide
  · intro z y _ _ h
    exact popGraph_supp_left 4 A 2 z y h
  · intro z x _ _ h
    exact popGraph_supp_right 4 A 2 z x h
  · intro d hd hsd
    have hcases : d = 0 ∨ d = 2 := by
      revert hsd
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [A]
    rcases hcases with rfl | rfl
    · refine ⟨0, 0, by omega, by omega, rfl, ?_⟩
      decide
    · refine ⟨0, 2, by omega, by omega, rfl, ?_⟩
      decide
  · decide

end Erdos142.BSGCore
