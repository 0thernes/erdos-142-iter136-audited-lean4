set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M007 — SSV Full Balog–Szemerédi–Gowers Bridge (`Erdos142.FullBSG`)

- **Author:** Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648), Independent Researcher
- **Original extract filename:** `SSV_FullBSG_Bridge.lean`
- **Original raw Lean 4.36.0 status:** `FAIL` (tactic compatibility errors in `finSum_swap` and `finSum_shift_split`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown` (Sudakov–Szemerédi–Vu graph-pruning and octuple-convolution
  bridge for the Balog–Szemerédi–Gowers theorem over `ℤ/Nℤ`)
- **Defects found:** None in the mathematical statements; all 24 original theorems are proved verbatim
  without weakening, plus a concrete non-vacuity witness `nonvacuity_bsg_full_ssv_hypotheses`.
- **Honest scope:** Erdős Problem #142 remains open worldwide. This standalone zero-Mathlib module
  formalizes the finite combinatorial SSV graph-pruning step on `ℤ/Nℤ` (good-center extraction,
  neighborhood pruning, good 2-step bridges, `Q_8` lower bound, and the difference-set bound
  `|A' - A'| * deg(z₀) * (η τ²)² ≤ 2 |A|⁸` given the 2-path gap hypothesis on `popGraph N A tau`).
  It does not prove the upstream additive-energy-to-2-path-gap reduction or any asymptotic bound on `r_k(N)`.
-/

namespace Erdos142.FullBSG

/-! ### Part 1: Self-Contained Primitives (Sums, Modular Shifts, Difference Sets) -/

def ind (b : Bool) : Nat := if b then 1 else 0

def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

private theorem finSum_zero : ∀ n, finSum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_zero n]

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
    exact Nat.add_le_add (finSum_mono n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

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
      simp only [h1, h2, ite_true, Nat.mod_eq_of_lt hlt]
    · by_cases h2 : m <= N - s
      · have heq : m = N - s := by omega
        have hmod : (m + s) % N = 0 := by
          have hms : m + s = N := by omega
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h1, h2, ite_true, ite_false]
        rw [hmod, hdiff, heq]
        simp [finSum]
      · have hlt_d : m + s - N < N := by omega
        have hmod : (m + s) % N = m - (N - s) := by
          have heq : m + s = (m + s - N) + N := by omega
          have hidx : m + s - N = m - (N - s) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_d, hidx]
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        simp only [h1, h2, ite_false]
        rw [hmod, hdiff]
        simp only [finSum]
        rw [Nat.add_assoc]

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
    simp only [hnot, ite_false, hdiff]
    have h2 := finSum_add_shift g s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega

theorem subMod_triangle (N x y z : Nat) (hN : 0 < N) (hx : x < N) (hy : y < N) (hz : z < N) :
    subMod N (subMod N y x) (subMod N z x) = subMod N y z := by
  unfold subMod
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz, Nat.mod_mod]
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
      have h4 : (z + (N - x)) % N + (N - (z + (N - x)) % N) = N := by omega
      calc ((z + (N - x)) + (N - (z + (N - x)) % N)) % N
          = ((z + (N - x)) % N + (N - (z + (N - x)) % N) % N) % N := Nat.add_mod _ _ _
        _ = ((z + (N - x)) % N % N + (N - (z + (N - x)) % N) % N) % N := by rw [Nat.mod_mod]
        _ = ((z + (N - x)) % N + (N - (z + (N - x)) % N)) % N := (Nat.add_mod _ _ _).symm
        _ = N % N := by rw [h4]
        _ = 0 := Nat.mod_self N
    rw [Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hy]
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
  apply hcancel _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, hsum_r]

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

def diffSet (N : Nat) (A B : Nat → Bool) (d : Nat) : Bool :=
  existsBelow (fun y => B y && A ((y + d) % N)) N

theorem diffSet_iff (N : Nat) (A B : Nat → Bool) (d : Nat) :
    diffSet N A B d = true ↔ ∃ y, y < N ∧ B y = true ∧ A ((y + d) % N) = true := by
  unfold diffSet
  rw [existsBelow_eq_true]
  constructor
  · intro ⟨y, hy, h⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨y, hy, h.1, h.2⟩
  · intro ⟨y, hy, hb, ha⟩
    exact ⟨y, hy, by simp [hb, ha]⟩

/-! ### Part 2: Representations, Popular Graph, `Q_4` & `Q_8` Convolutions -/

def setCard (N : Nat) (A : Nat → Bool) : Nat :=
  finSum (fun x => ind (A x)) N

def repDiff (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun x => ind (A x) * ind (A ((x + d) % N))) N

def quadRepCount (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun d1 => repDiff N A d1 * repDiff N A (subMod N d d1)) N

def octRepCount (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  finSum (fun d1 => quadRepCount N A d1 * quadRepCount N A (subMod N d d1)) N

def popGraph (N : Nat) (A : Nat → Bool) (tau z x : Nat) : Bool :=
  A z && A x && decide (tau <= repDiff N A (subMod N x z))

def degOut (N : Nat) (G : Nat → Nat → Bool) (z : Nat) : Nat :=
  finSum (fun y => ind (G z y)) N

def codeg (N : Nat) (G : Nat → Nat → Bool) (x y : Nat) : Nat :=
  finSum (fun z => ind (G z x) * ind (G z y)) N

def totalTwoPaths (N : Nat) (G : Nat → Nat → Bool) : Nat :=
  finSum (fun z => degOut N G z * degOut N G z) N

def badDegInNbr (N : Nat) (G : Nat → Nat → Bool) (eta z x : Nat) : Nat :=
  finSum (fun y => if codeg N G x y < eta then ind (G z x) * ind (G z y) else 0) N

def badPairsInNbr (N : Nat) (G : Nat → Nat → Bool) (eta z : Nat) : Nat :=
  finSum (fun x => badDegInNbr N G eta z x) N

def totalBadTwoPaths (N : Nat) (G : Nat → Nat → Bool) (eta : Nat) : Nat :=
  finSum (fun z => badPairsInNbr N G eta z) N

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

theorem sum_quadRepCount_eq_card_pow4 (N : Nat) (A : Nat → Bool) :
    finSum (fun d => quadRepCount N A d) N =
      (setCard N A * setCard N A) * (setCard N A * setCard N A) := by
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
    rw [finSum_congr N hshift, finSum_mod_shift_eq (repDiff N A) N (N - d1) (Nat.sub_le N d1),
        sum_repDiff_eq_card_sq]
  rw [finSum_congr N hinner, finSum_mul_right, sum_repDiff_eq_card_sq]

/-- **EXACT OCTUPLE CONVOLUTION MASS IDENTITY**: `∑_{d < N} Q_8(d) = |A|^8`. -/
theorem sum_octRepCount_eq_card_pow8 (N : Nat) (A : Nat → Bool) :
    let c4 := (setCard N A * setCard N A) * (setCard N A * setCard N A)
    finSum (fun d => octRepCount N A d) N = c4 * c4 := by
  dsimp only
  unfold octRepCount
  rw [finSum_swap]
  have hinner : ∀ d1, d1 < N →
      finSum (fun d => quadRepCount N A d1 * quadRepCount N A (subMod N d d1)) N =
      quadRepCount N A d1 * ((setCard N A * setCard N A) * (setCard N A * setCard N A)) := by
    intro d1 hd1
    rw [finSum_mul_left]
    have hshift : ∀ d, d < N → quadRepCount N A (subMod N d d1) = quadRepCount N A ((d + (N - d1)) % N) := by
      intro d _
      unfold subMod
      rw [Nat.mod_eq_of_lt hd1]
    rw [finSum_congr N hshift, finSum_mod_shift_eq (quadRepCount N A) N (N - d1) (Nat.sub_le N d1),
        sum_quadRepCount_eq_card_pow4]
  rw [finSum_congr N hinner, finSum_mul_right, sum_quadRepCount_eq_card_pow4]

theorem repDiff_subMod_symm (N : Nat) (A : Nat → Bool) (x z : Nat) (hN : 0 < N) (hx : x < N) (hz : z < N) :
    repDiff N A (subMod N x z) = repDiff N A (subMod N z x) := by
  unfold repDiff
  let s := subMod N x z
  have hs : s <= N := Nat.le_of_lt (Nat.mod_lt _ hN)
  have hinv : ∀ u, u < N →
      ind (A u) * ind (A ((u + subMod N x z) % N)) =
      ind (A ((u + s) % N)) * ind (A (((u + s) % N + subMod N z x) % N)) := by
    intro u hu
    have hround : ((u + s) % N + subMod N z x) % N = u := by
      unfold s subMod
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz]
      have hstep : ((u + (x + (N - z)) % N) % N + (z + (N - x)) % N) % N =
                   ((u + (x + (N - z))) + (z + (N - x))) % N := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod (u + (x + (N - z)) % N), Nat.add_mod u, Nat.mod_mod, ← Nat.add_mod u]
        rw [← Nat.add_mod]
      rw [hstep]
      have hre : u + (x + (N - z)) + (z + (N - x)) = (u + N) + N := by omega
      rw [hre, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    rw [hround, Nat.mul_comm]
  rw [finSum_congr N hinv]
  exact finSum_mod_shift_eq (fun y => ind (A y) * ind (A ((y + subMod N z x) % N))) N s hs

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
    · simp only [ind, ite_true, Nat.mul_one, Nat.one_mul]
      unfold popGraph at hzx hzy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzx hzy
      have h1 : tau <= repDiff N A (subMod N z x) := by
        rw [← repDiff_subMod_symm N A x z hN hx hz]
        exact hzx.2
      exact Nat.mul_le_mul h1 hzy.2

/-! ### Part 3: SSV Good-Center Extraction & Vertex Pruning -/

/-- Exact Masked Averaging Subtraction Lemma over `Nat`:
    If `T + ∑_{z<N} ind(A z) * g z <= ∑_{z<N} ind(A z) * f z` and `0 < |A|`,
    then `∃ z0 < N` with `A z0 = true` and `T + |A| * g z0 <= |A| * f z0`. -/
theorem masked_avg_sub_exists (N : Nat) (A : Nat → Bool) (f g : Nat → Nat) (T : Nat)
    (hA : 0 < setCard N A)
    (hsum : T + finSum (fun z => ind (A z) * g z) N <= finSum (fun z => ind (A z) * f z) N) :
    ∃ z0, z0 < N ∧ A z0 = true ∧ T + setCard N A * g z0 <= setCard N A * f z0 := by
  by_cases hex : ∃ z0, z0 < N ∧ A z0 = true ∧ T + setCard N A * g z0 <= setCard N A * f z0
  · exact hex
  · exfalso
    have hall : ∀ z, z < N → A z = true → setCard N A * f z < T + setCard N A * g z := by
      intro z hz haz
      by_cases hle : T + setCard N A * g z <= setCard N A * f z
      · exact absurd ⟨z, hz, haz, hle⟩ hex
      · omega
    have hstrict : ∀ m, 0 < finSum (fun z => ind (A z)) m → m <= N →
        finSum (fun z => ind (A z) * (setCard N A * f z)) m <
        finSum (fun z => ind (A z) * (T + setCard N A * g z)) m := by
      intro m
      induction m with
      | zero =>
        intro h0
        simp [finSum] at h0
      | succ k ih =>
        intro hk hle
        simp only [finSum] at hk ⊢
        cases hak : A k
        · have hf0 : ind false = 0 := rfl
          rw [hak] at hk
          rw [hf0, Nat.add_zero] at hk
          rw [hf0, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
          exact ih hk (Nat.le_of_lt hle)
        · have ht1 : ind true = 1 := rfl
          rw [ht1, Nat.one_mul, Nat.one_mul]
          have hlast := hall k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle) hak
          have hge_prefix :
              finSum (fun z => ind (A z) * (setCard N A * f z)) k <=
              finSum (fun z => ind (A z) * (T + setCard N A * g z)) k := by
            apply finSum_mono k
            intro z hz
            cases haz : A z
            · simp [ind]
            · simp only [ind, ite_true, Nat.one_mul]
              exact Nat.le_of_lt (hall z (Nat.lt_trans hz hle) haz)
          omega
    have hlt_all := hstrict N hA (Nat.le_refl N)
    have hlhs : finSum (fun z => ind (A z) * (setCard N A * f z)) N =
                setCard N A * finSum (fun z => ind (A z) * f z) N := by
      rw [← finSum_mul_left (setCard N A)]
      apply finSum_congr N
      intro z _
      grind
    have hrhs : finSum (fun z => ind (A z) * (T + setCard N A * g z)) N =
                setCard N A * T + setCard N A * finSum (fun z => ind (A z) * g z) N := by
      have h1 : ∀ z, z < N →
          ind (A z) * (T + setCard N A * g z) =
          ind (A z) * T + setCard N A * (ind (A z) * g z) := by
        intro z _
        grind
      rw [finSum_congr N h1, finSum_add, finSum_mul_right T, finSum_mul_left (setCard N A)]
      unfold setCard
      rw [Nat.mul_comm (finSum (fun z => ind (A z)) N) T]
    rw [hlhs, hrhs] at hlt_all
    have hmul_sum : setCard N A * T + setCard N A * finSum (fun z => ind (A z) * g z) N <=
                    setCard N A * finSum (fun z => ind (A z) * f z) N := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (setCard N A) hsum
    omega

/-- **SSV THEOREM 1 (Good Center Extraction)**:
    If `0 < |A|` and `T + W * totalBadTwoPaths N G eta <= totalTwoPaths N G` for `G` supported on `A`,
    then `∃ z0 < N` (`A z0 = true`) with:
      (1) `T <= |A| * deg(z0)^2`
      (2) `W * badPairsInNbr(z0) <= deg(z0)^2`. -/
theorem ssv_good_center_exists (N : Nat) (A : Nat → Bool) (G : Nat → Nat → Bool) (eta W T : Nat)
    (hA : 0 < setCard N A)
    (hsupp : ∀ z y, z < N → y < N → G z y = true → A z = true)
    (hgap : T + W * totalBadTwoPaths N G eta <= totalTwoPaths N G) :
    ∃ z0, z0 < N ∧ A z0 = true ∧
      T <= setCard N A * (degOut N G z0 * degOut N G z0) ∧
      W * badPairsInNbr N G eta z0 <= degOut N G z0 * degOut N G z0 := by
  have hzero_deg : ∀ z, z < N → A z = false → degOut N G z = 0 := by
    intro z hz haz
    unfold degOut
    have hz0 : ∀ y, y < N → ind (G z y) = 0 := by
      intro y hy
      cases hg : G z y
      · rfl
      · have ha := hsupp z y hz hy hg
        rw [ha] at haz
        contradiction
    rw [finSum_congr N hz0]
    exact finSum_zero N
  have hzero_bad : ∀ z, z < N → A z = false → badPairsInNbr N G eta z = 0 := by
    intro z hz haz
    unfold badPairsInNbr badDegInNbr
    have hz0 : ∀ x, x < N →
        finSum (fun y => if codeg N G x y < eta then ind (G z x) * ind (G z y) else 0) N = 0 := by
      intro x hx
      have hy0 : ∀ y, y < N → (if codeg N G x y < eta then ind (G z x) * ind (G z y) else 0) = 0 := by
        intro y _
        cases hg : G z x
        · simp [ind]
        · have ha := hsupp z x hz hx hg
          rw [ha] at haz
          contradiction
      rw [finSum_congr N hy0]
      exact finSum_zero N
    rw [finSum_congr N hz0]
    exact finSum_zero N
  have hmask_f : totalTwoPaths N G = finSum (fun z => ind (A z) * (degOut N G z * degOut N G z)) N := by
    unfold totalTwoPaths
    apply finSum_congr N
    intro z hz
    cases haz : A z
    · simp [ind, hzero_deg z hz haz]
    · simp [ind]
  have hmask_g : W * totalBadTwoPaths N G eta =
                 finSum (fun z => ind (A z) * (W * badPairsInNbr N G eta z)) N := by
    unfold totalBadTwoPaths
    rw [← finSum_mul_left W]
    apply finSum_congr N
    intro z hz
    cases haz : A z
    · simp [ind, hzero_bad z hz haz]
    · simp [ind]
  rw [hmask_f, hmask_g] at hgap
  match masked_avg_sub_exists N A (fun z => degOut N G z * degOut N G z)
          (fun z => W * badPairsInNbr N G eta z) T hA hgap with
  | ⟨z0, hz0, haz0, hineq⟩ =>
    have h1 : T <= setCard N A * (degOut N G z0 * degOut N G z0) := by omega
    have h2m : setCard N A * (W * badPairsInNbr N G eta z0) <=
               setCard N A * (degOut N G z0 * degOut N G z0) := by omega
    have h2 : W * badPairsInNbr N G eta z0 <= degOut N G z0 * degOut N G z0 :=
      Nat.le_of_mul_le_mul_left h2m hA
    exact ⟨z0, hz0, haz0, h1, h2⟩

/-- SSV Pruned Core inside neighborhood `U = N_G(z0)`:
    keeps vertices `x ∈ U` with `4 * badDegInNbr N G eta z0 x <= degOut N G z0`. -/
def prunedCore (N : Nat) (G : Nat → Nat → Bool) (eta z0 x : Nat) : Bool :=
  G z0 x && decide (4 * badDegInNbr N G eta z0 x <= degOut N G z0)

/-- **SSV THEOREM 2 (Vertex Pruning Preserves Half the Neighborhood)**:
    If `8 * badPairsInNbr N G eta z0 <= degOut N G z0 ^ 2`, then
      `degOut N G z0 <= 2 * setCard N (prunedCore N G eta z0)`. -/
theorem ssv_pruned_core_card_lb (N : Nat) (G : Nat → Nat → Bool) (eta z0 : Nat)
    (hbad : 8 * badPairsInNbr N G eta z0 <= degOut N G z0 * degOut N G z0) :
    degOut N G z0 <= 2 * setCard N (prunedCore N G eta z0) := by
  let U_sz := degOut N G z0
  let delCard := finSum (fun x => if G z0 x && !decide (4 * badDegInNbr N G eta z0 x <= degOut N G z0) then 1 else 0) N
  have hsplit : U_sz = setCard N (prunedCore N G eta z0) + delCard := by
    unfold U_sz degOut setCard prunedCore delCard
    rw [← finSum_add]
    apply finSum_congr N
    intro x _
    cases hgx : G z0 x
    · simp [ind]
    · by_cases hle : 4 * badDegInNbr N G eta z0 x <= degOut N G z0
      · simp [ind, hle]
      · simp [ind, hle]
  have hmarkov : delCard * U_sz <= 4 * badPairsInNbr N G eta z0 := by
    unfold delCard badPairsInNbr
    rw [← finSum_mul_right U_sz, ← finSum_mul_left 4]
    apply finSum_mono N
    intro x _
    cases hgx : G z0 x
    · simp
    · by_cases hle : 4 * badDegInNbr N G eta z0 x <= degOut N G z0
      · simp [hle]
      · simp only [hle, decide_false, Bool.not_false, Bool.and_self, ite_true, Nat.one_mul]
        change degOut N G z0 <= 4 * badDegInNbr N G eta z0 x
        omega
  by_cases hu0 : U_sz = 0
  · change U_sz <= 2 * setCard N (prunedCore N G eta z0)
    omega
  · have hupos : 0 < U_sz := Nat.pos_of_ne_zero hu0
    have h2d : 2 * delCard * U_sz <= U_sz * U_sz := by
      have h1 : 2 * (delCard * U_sz) <= 2 * (4 * badPairsInNbr N G eta z0) :=
        Nat.mul_le_mul_left 2 hmarkov
      have h2 : 2 * (4 * badPairsInNbr N G eta z0) = 8 * badPairsInNbr N G eta z0 := by omega
      rw [h2] at h1
      have h3 : 2 * delCard * U_sz = 2 * (delCard * U_sz) := by rw [Nat.mul_assoc]
      rw [h3]
      exact Nat.le_trans h1 hbad
    have hdel_le : 2 * delCard <= U_sz := Nat.le_of_mul_le_mul_right h2d hupos
    change U_sz <= 2 * setCard N (prunedCore N G eta z0)
    omega

/-! ### Part 4: Good 2-Step Bridges & Octuple Difference-Set Bound -/

def goodBridges (N : Nat) (G : Nat → Nat → Bool) (eta z0 x y : Nat) : Nat :=
  finSum (fun w => if G z0 w && decide (eta <= codeg N G x w) && decide (eta <= codeg N G w y) then 1 else 0) N

theorem codeg_symm (N : Nat) (G : Nat → Nat → Bool) (x y : Nat) :
    codeg N G x y = codeg N G y x := by
  unfold codeg
  apply finSum_congr N
  intro z _
  exact Nat.mul_comm _ _

/-- Every pair `(x, y)` in `prunedCore` has at least `deg(z0) / 2` good bridges `w ∈ N_G(z0)`. -/
theorem ssv_good_bridges_lb (N : Nat) (G : Nat → Nat → Bool) (eta z0 x y : Nat)
    (hx : prunedCore N G eta z0 x = true)
    (hy : prunedCore N G eta z0 y = true) :
    degOut N G z0 <= 2 * goodBridges N G eta z0 x y := by
  unfold prunedCore at hx hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have hcov : degOut N G z0 <=
      goodBridges N G eta z0 x y + badDegInNbr N G eta z0 x + badDegInNbr N G eta z0 y := by
    unfold degOut goodBridges badDegInNbr
    rw [← finSum_add, ← finSum_add]
    apply finSum_mono N
    intro w _
    rw [codeg_symm N G w y]
    cases hgw : G z0 w
    · simp [ind]
    · by_cases h1 : codeg N G x w < eta
      · by_cases h2 : codeg N G y w < eta
        · simp [ind, hx.1, hy.1, h1, h2]
        · simp [ind, hx.1, h1, h2]
      · by_cases h2 : codeg N G y w < eta
        · simp [ind, hy.1, h1, h2]
        · have hge1 : eta <= codeg N G x w := by omega
          have hge2 : eta <= codeg N G y w := by omega
          simp [ind, h1, h2, hge1, hge2]
  omega

/-- **SSV THEOREM 3 (Exact `Q_8` Representation Lower Bound on Pruned-Core Pairs)**:
    For ANY `x, y < N` in `prunedCore N (popGraph N A tau) eta z0`:
      `degOut(z0) * ((eta * tau^2) * (eta * tau^2)) <= 2 * octRepCount N A (subMod N y x)`. -/
theorem ssv_octRep_lower_bound (N : Nat) (A : Nat → Bool) (tau eta z0 x y : Nat)
    (hN : 0 < N) (hx_lt : x < N) (hy_lt : y < N)
    (hx : prunedCore N (popGraph N A tau) eta z0 x = true)
    (hy : prunedCore N (popGraph N A tau) eta z0 y = true) :
    degOut N (popGraph N A tau) z0 * ((eta * (tau * tau)) * (eta * (tau * tau))) <=
      2 * octRepCount N A (subMod N y x) := by
  let G := popGraph N A tau
  let M := (eta * (tau * tau)) * (eta * (tau * tau))
  have hbr : degOut N G z0 <= 2 * goodBridges N G eta z0 x y :=
    ssv_good_bridges_lb N G eta z0 x y hx hy
  have hq8 : goodBridges N G eta z0 x y * M <= octRepCount N A (subMod N y x) := by
    unfold goodBridges octRepCount
    rw [← finSum_mul_right M]
    have hreindex :
        finSum (fun d1 => quadRepCount N A d1 * quadRepCount N A (subMod N (subMod N y x) d1)) N =
        finSum (fun w => quadRepCount N A (subMod N w x) * quadRepCount N A (subMod N (subMod N y x) (subMod N w x))) N := by
      have hshift : ∀ w, w < N →
          quadRepCount N A (subMod N w x) * quadRepCount N A (subMod N (subMod N y x) (subMod N w x)) =
          quadRepCount N A ((w + (N - x)) % N) * quadRepCount N A (subMod N (subMod N y x) ((w + (N - x)) % N)) := by
        intro w _
        unfold subMod
        rw [Nat.mod_eq_of_lt hx_lt]
      rw [finSum_congr N hshift]
      exact (finSum_mod_shift_eq (fun d1 => quadRepCount N A d1 * quadRepCount N A (subMod N (subMod N y x) d1))
              N (N - x) (Nat.sub_le N x)).symm
    rw [hreindex]
    apply finSum_mono N
    intro w hw
    rw [subMod_triangle N x y w hN hx_lt hy_lt hw]
    by_cases hcond : (G z0 w && decide (eta <= codeg N G x w) && decide (eta <= codeg N G w y)) = true
    · simp only [hcond, ite_true, Nat.one_mul]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have h1 : eta * (tau * tau) <= quadRepCount N A (subMod N w x) :=
        Nat.le_trans (Nat.mul_le_mul_right (tau * tau) hcond.1.2)
                     (bsg_2path_quad_lower_bound N A tau x w hN hx_lt hw)
      have h2 : eta * (tau * tau) <= quadRepCount N A (subMod N y w) :=
        Nat.le_trans (Nat.mul_le_mul_right (tau * tau) hcond.2)
                     (bsg_2path_quad_lower_bound N A tau w y hN hw hy_lt)
      exact Nat.mul_le_mul h1 h2
    · simp [hcond]
  calc
    degOut N G z0 * M <= (2 * goodBridges N G eta z0 x y) * M := Nat.mul_le_mul_right M hbr
    _                 = 2 * (goodBridges N G eta z0 x y * M) := by rw [Nat.mul_assoc]
    _                 <= 2 * octRepCount N A (subMod N y x) := Nat.mul_le_mul_left 2 hq8

/-- **MAIN SSV BALOG–SZEMERÉDI–GOWERS BRIDGE THEOREM (PURE LEAN 4 CORE)**:
    Given `0 < N`, `0 < |A|`, and `T + 8 * totalBadTwoPaths <= totalTwoPaths` on `G_tau = popGraph N A tau`,
    there exists a center `z0 < N` (`A z0 = true`) such that the pruned core
      `A' := prunedCore N (popGraph N A tau) eta z0`
    simultaneously satisfies:
      (1) Subset of `A`: `∀ x < N, A' x = true → A x = true`
      (2) Large neighborhood: `T <= |A| * deg(z0)^2`
      (3) Large pruned core: `deg(z0) <= 2 * |A'|`
      (4) Bounded difference set:
            `|A' - A'| * (deg(z0) * (eta * tau^2)^2) <= 2 * |A|^8`. -/
theorem bsg_full_ssv_theorem (N : Nat) (A : Nat → Bool) (tau eta T : Nat)
    (hN : 0 < N) (hA : 0 < setCard N A)
    (hgap : T + 8 * totalBadTwoPaths N (popGraph N A tau) eta <=
            totalTwoPaths N (popGraph N A tau)) :
    ∃ z0, z0 < N ∧ A z0 = true ∧
      let G := popGraph N A tau
      let A' := prunedCore N G eta z0
      (∀ x, x < N → A' x = true → A x = true) ∧
      T <= setCard N A * (degOut N G z0 * degOut N G z0) ∧
      degOut N G z0 <= 2 * setCard N A' ∧
      setCard N (diffSet N A' A') * (degOut N G z0 * ((eta * (tau * tau)) * (eta * (tau * tau)))) <=
        2 * (((setCard N A * setCard N A) * (setCard N A * setCard N A)) *
             ((setCard N A * setCard N A) * (setCard N A * setCard N A))) := by
  let G := popGraph N A tau
  have hsupp : ∀ z y, z < N → y < N → G z y = true → A z = true := by
    intro z y _ _ hzy
    unfold G popGraph at hzy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hzy
    exact hzy.1.1
  match ssv_good_center_exists N A G eta 8 T hA hsupp hgap with
  | ⟨z0, hz0, haz0, hdeg_lb, hbad_ub⟩ =>
    refine ⟨z0, hz0, haz0, ?_, hdeg_lb, ?_, ?_⟩
    · intro x _ hx
      unfold prunedCore popGraph at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      exact hx.1.1.2
    · exact ssv_pruned_core_card_lb N G eta z0 hbad_ub
    · let A' := prunedCore N G eta z0
      let K := degOut N G z0 * ((eta * (tau * tau)) * (eta * (tau * tau)))
      rw [← sum_octRepCount_eq_card_pow8 N A]
      unfold setCard
      rw [← finSum_mul_right K, ← finSum_mul_left 2]
      apply finSum_mono N
      intro d hd
      cases hdiff : diffSet N A' A' d
      · simp [ind]
      · simp only [ind, ite_true, Nat.one_mul]
        rw [diffSet_iff] at hdiff
        match hdiff with
        | ⟨x, hx_lt, hx_in, hy_in⟩ =>
          have hy_lt : (x + d) % N < N := Nat.mod_lt _ hN
          have hsub : subMod N ((x + d) % N) x = d := by
            unfold subMod
            rw [Nat.mod_eq_of_lt hx_lt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hre : x + d + (N - x) = d + N := by omega
            rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
          have hlb := ssv_octRep_lower_bound N A tau eta z0 x ((x + d) % N) hN hx_lt hy_lt hx_in hy_in
          rw [hsub] at hlb
          exact hlb

/-! ### Part 5: Non-Vacuity Witness for `bsg_full_ssv_theorem` -/

/-- Non-vacuity witness showing the hypotheses of `bsg_full_ssv_theorem` are jointly satisfiable
    with strictly positive parameters on a proper subset `A = {0, 2} ⊊ ℤ/4ℤ` (`|A| = 2, τ = 2, η = 2, T = 8`). -/
theorem nonvacuity_bsg_full_ssv_hypotheses :
    ∃ (N : Nat) (A : Nat → Bool) (tau eta T : Nat),
      0 < N ∧ 0 < setCard N A ∧ setCard N A < N ∧ 0 < tau ∧ 0 < eta ∧ 0 < T ∧
      T + 8 * totalBadTwoPaths N (popGraph N A tau) eta <=
        totalTwoPaths N (popGraph N A tau) := by
  refine ⟨4, (fun x => x % 2 == 0), 2, 2, 8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Erdos142.FullBSG
