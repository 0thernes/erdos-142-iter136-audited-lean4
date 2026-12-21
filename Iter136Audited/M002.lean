set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M002
  ===================================================================
  Original draft filename: `BourgainRegularBohr_v2.lean`
  Namespace:               `Erdos142.RegularBohr`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         E_FormalizedKnown
  Audit verdict:           VERIFIED_ORIGINAL_STATEMENTS

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142 or establishes an asymptotic formula for `r_k(N)`.
  - This module is a standalone, zero-import, zero-Mathlib Lean 4.36.0
    formalization of classical additive-combinatorics infrastructure for
    discrete Bohr sets in `Z / N Z` (Bourgain 1999; Tao–Vu):
      1. Exact discrete torus metric `distMod` on `Z / N Z` and triangle
         inequality (`distMod_add_le`).
      2. Finite-group Bohr set membership `inBohr` and exact cardinality
         `bohrCard`.
      3. Unconditional `4 ^ Gamma.length` Bohr doubling bound
         `bohrCard_double_le`: `|B(Gamma, 2 * rho)| <= 4 ^ |Gamma| * |B(Gamma, rho)|`.
      4. Unconditional single-step two-sided regular Bohr radius existence
         `bourgain_regular_bohr_unconditional`: given any `N > 0`, `Gamma`,
         base radius `r0`, step `delta`, count `K` with `2 * K * delta <= r0`,
         and `b <= a` satisfying `4 ^ |Gamma| * b ^ K < a ^ K`, there exists
         `rho = r0 + (2 * i + 1) * delta` (`i < K`) satisfying the three
         two-sided fixed-step regularity inequalities.
      5. General parameter nonvacuity (`nonvacuity_bourgain_regular_bohr`)
         showing the parameter hypotheses are jointly satisfiable for every
         `N > 0`, `Gamma`, `delta`, and rational tolerance `0 < b < a`.
  - What is NOT proved: uniform multi-scale Bourgain regularity (simultaneous
    linear-in-`|kappa|` bounds across all scales `|kappa| <= 1 / (100 * |Gamma|)`)
    is not formalized here.
  - Forensic audit result: zero mathematical defects were found in any of the
    31 original theorem statements; all 31 original statements are preserved
    verbatim without weakening. Raw compilation under Lean 4.36.0 failed solely
    due to Lean 4.36.0 elaboration/tactic drift (`have`-elaborated `let` in
    `distMod`/`boxIdx` needing `dsimp only`, `rw` rewriting both sides of modular
    identities, `List.not_mem_nil` signature, `Nat.add_mod_left` vs
    `Nat.mod_add_mod`, and `simp` rewriting `BEq`/`+ 1`/substitutions eagerly).
-/

namespace Erdos142.RegularBohr


/-! ### Part 1: Exact Discrete Torus Metric on `Z / N Z` -/


def distMod (N x : Nat) : Nat :=
  let r := x % N
  if r <= N - r then r else N - r


theorem distMod_zero (N : Nat) : distMod N 0 = 0 := by
  unfold distMod
  simp


theorem distMod_mod (N x : Nat) : distMod N (x % N) = distMod N x := by
  unfold distMod
  simp


theorem distMod_neg (N x : Nat) (hN : 0 < N) : distMod N (N - x % N) = distMod N x := by
  unfold distMod
  dsimp only
  have hlt : x % N < N := Nat.mod_lt x hN
  by_cases hz : x % N = 0
  · simp [hz]
  · have hlt2 : N - x % N < N := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    have hsub : N - (N - x % N) = x % N := by omega
    rw [hsub]
    split <;> split <;> omega


private theorem mod_eq_sub_of_ge_lt {a N : Nat} (hge : N <= a) (hlt : a - N < N) :
    a % N = a - N := by
  have h1 : a = (a - N) + N := by omega
  calc
    a % N = ((a - N) + N) % N := congrArg (· % N) h1
    _ = (a - N) % N := Nat.add_mod_right _ N
    _ = a - N := Nat.mod_eq_of_lt hlt


theorem distMod_add_le (N x y : Nat) (hN : 0 < N) :
    distMod N (x + y) <= distMod N x + distMod N y := by
  unfold distMod
  dsimp only
  have hx : x % N < N := Nat.mod_lt x hN
  have hy : y % N < N := Nat.mod_lt y hN
  rw [Nat.add_mod x y N]
  by_cases hsum : x % N + y % N < N
  · rw [Nat.mod_eq_of_lt hsum]
    split <;> split <;> split <;> omega
  · have hm : (x % N + y % N) % N = x % N + y % N - N :=
      mod_eq_sub_of_ge_lt (by omega) (by omega)
    rw [hm]
    split <;> split <;> split <;> omega


/-! ### Part 2: Finite-Group Bohr Sets & Exact Cardinality -/


def inBohr (N : Nat) (Gamma : List Nat) (rho x : Nat) : Bool :=
  Gamma.all (fun g => decide (distMod N (g * x) <= rho))


theorem inBohr_iff (N : Nat) (Gamma : List Nat) (rho x : Nat) :
    inBohr N Gamma rho x = true ↔ ∀ g ∈ Gamma, distMod N (g * x) <= rho := by
  unfold inBohr
  simp [List.all_eq_true]


theorem inBohr_zero (N : Nat) (Gamma : List Nat) (rho : Nat) :
    inBohr N Gamma rho 0 = true := by
  rw [inBohr_iff]
  intro g _
  simp [distMod_zero]


theorem inBohr_mono {N : Nat} {Gamma : List Nat} {r1 r2 x : Nat}
    (hr : r1 <= r2) (hx : inBohr N Gamma r1 x = true) :
    inBohr N Gamma r2 x = true := by
  rw [inBohr_iff] at hx ⊢
  intro g hg
  exact Nat.le_trans (hx g hg) hr


theorem inBohr_add {N : Nat} {Gamma : List Nat} {r1 r2 x y : Nat} (hN : 0 < N)
    (hx : inBohr N Gamma r1 x = true) (hy : inBohr N Gamma r2 y = true) :
    inBohr N Gamma (r1 + r2) (x + y) = true := by
  rw [inBohr_iff] at hx hy ⊢
  intro g hg
  rw [Nat.mul_add]
  exact Nat.le_trans (distMod_add_le N (g * x) (g * y) hN) (Nat.add_le_add (hx g hg) (hy g hg))


theorem inBohr_mod (N : Nat) (Gamma : List Nat) (rho x : Nat) :
    inBohr N Gamma rho (x % N) = inBohr N Gamma rho x := by
  unfold inBohr
  have hfn : (fun g => decide (distMod N (g * (x % N)) <= rho)) =
             (fun g => decide (distMod N (g * x) <= rho)) := by
    funext g
    have h1 : (g * (x % N)) % N = (g * x) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : distMod N (g * (x % N)) = distMod N (g * x) := by
      unfold distMod
      rw [h1]
    rw [h2]
  rw [hfn]


def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow p k + if p k then 1 else 0


theorem countBelow_mono {p q : Nat → Bool}
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ k, countBelow p k <= countBelow q k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [countBelow]
    have ih := countBelow_mono hpq k
    cases hpx : p k
    · simp
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · have hqx := hpq k hpx
      simp [hqx]
      exact ih


theorem countBelow_pos_of_zero {p : Nat → Bool} (h0 : p 0 = true) :
    ∀ k, 0 < k → 0 < countBelow p k
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => by simp [countBelow, h0]
  | k + 2, _ => by
    have ih := countBelow_pos_of_zero h0 (k + 1) (Nat.succ_pos k)
    change 0 < countBelow p (k + 1) + if p (k + 1) then 1 else 0
    omega


def bohrCard (N : Nat) (Gamma : List Nat) (rho : Nat) : Nat :=
  countBelow (inBohr N Gamma rho) N


theorem bohrCard_pos {N : Nat} (hN : 0 < N) (Gamma : List Nat) (rho : Nat) :
    0 < bohrCard N Gamma rho :=
  countBelow_pos_of_zero (inBohr_zero N Gamma rho) N hN


theorem bohrCard_mono {N : Nat} {Gamma : List Nat} {r1 r2 : Nat} (hr : r1 <= r2) :
    bohrCard N Gamma r1 <= bohrCard N Gamma r2 :=
  countBelow_mono (fun _ hx => inBohr_mono hr hx) N


/-! ### Part 3: Unconditional 4^|Gamma| Bohr Doubling Theorem -/


/-- Exact 4-box coordinate partition of `[-2*rho, 2*rho]` mod `N`:
    box 0: `r ∈ [0, rho]`, box 1: `r ∈ (rho, 2*rho]`,
    box 2: `N - r ∈ [0, rho]`, box 3: `N - r ∈ (rho, 2*rho]`. -/
def boxIdx (N rho g x : Nat) : Nat :=
  let r := (g * x) % N
  if r <= rho then 0
  else if r <= 2 * rho then 1
  else if N - r <= rho then 2
  else 3


theorem boxIdx_lt_four (N rho g x : Nat) : boxIdx N rho g x < 4 := by
  unfold boxIdx
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega


/-- Base-4 integer encoding of the `Gamma`-box tuple of `x`, strictly `< 4 ^ Gamma.length`. -/
def boxCode (N rho : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | g :: gs, x => boxIdx N rho g x + 4 * boxCode N rho gs x


theorem boxCode_lt_pow (N rho : Nat) :
    ∀ (Gamma : List Nat) (x : Nat), boxCode N rho Gamma x < 4 ^ Gamma.length
  | [], _ => by simp [boxCode]
  | g :: gs, x => by
    simp only [boxCode, List.length_cons, Nat.pow_succ]
    have h1 : boxIdx N rho g x < 4 := boxIdx_lt_four N rho g x
    have h2 : boxCode N rho gs x < 4 ^ gs.length := boxCode_lt_pow N rho gs x
    omega


theorem boxCode_eq_imp_forall (N rho : Nat) :
    ∀ (Gamma : List Nat) (x y : Nat),
      boxCode N rho Gamma x = boxCode N rho Gamma y →
      ∀ g ∈ Gamma, boxIdx N rho g x = boxIdx N rho g y
  | [], _, _, _, _, hg => by simp at hg
  | g0 :: gs, x, y, heq, g, hg => by
    simp only [boxCode] at heq
    have hx4 : boxIdx N rho g0 x < 4 := boxIdx_lt_four N rho g0 x
    have hy4 : boxIdx N rho g0 y < 4 := boxIdx_lt_four N rho g0 y
    have hhead : boxIdx N rho g0 x = boxIdx N rho g0 y := by omega
    have htail : boxCode N rho gs x = boxCode N rho gs y := by omega
    match List.mem_cons.mp hg with
    | Or.inl h =>
      rw [h]
      exact hhead
    | Or.inr h => exact boxCode_eq_imp_forall N rho gs x y htail g h


/-- Key modular difference lemma: if `distMod N (g*x) <= 2*rho`, `distMod N (g*y) <= 2*rho`,
    and `boxIdx N rho g x = boxIdx N rho g y`, then `distMod N (g * (x + (N - y % N))) <= rho`. -/
theorem same_boxIdx_sub_le (N rho g x y : Nat) (hN : 0 < N)
    (hx : distMod N (g * x) <= 2 * rho)
    (hy : distMod N (g * y) <= 2 * rho)
    (hbox : boxIdx N rho g x = boxIdx N rho g y) :
    distMod N (g * (x + (N - y % N))) <= rho := by
  have hmod_diff : (g * (x + (N - y % N))) % N = ((g * x) % N + (N - (g * y) % N)) % N := by
    have hlt_y : y % N < N := Nat.mod_lt y hN
    have hlt_gy : (g * y) % N < N := Nat.mod_lt (g * y) hN
    have hadd_g : g * (N - y % N) + g * (y % N) = g * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_y)]
    have hgy_mod : (g * (y % N)) % N = (g * y) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hneg_mod : (g * (N - y % N)) % N = (N - (g * y) % N) % N := by
      have hsum0 : (g * (N - y % N) + (g * y) % N) % N = 0 := by
        rw [Nat.add_mod, ← hgy_mod, Nat.mod_mod, ← Nat.add_mod, hadd_g]
        simp [Nat.mul_mod_left]
      have hlt_a : (g * (N - y % N)) % N < N := Nat.mod_lt _ hN
      by_cases hz : (g * y) % N = 0
      · rw [hz] at hsum0 ⊢
        simp at hsum0 ⊢
        exact hsum0
      · have hlt_r : N - (g * y) % N < N := by omega
        rw [Nat.mod_eq_of_lt hlt_r]
        have hsum2 : ((g * (N - y % N)) % N + (g * y) % N) % N = 0 := by
          rw [Nat.mod_add_mod]
          exact hsum0
        by_cases hlt_s : (g * (N - y % N)) % N + (g * y) % N < N
        · rw [Nat.mod_eq_of_lt hlt_s] at hsum2
          omega
        · have hm : ((g * (N - y % N)) % N + (g * y) % N) % N =
                    (g * (N - y % N)) % N + (g * y) % N - N :=
            mod_eq_sub_of_ge_lt (by omega) (by omega)
          rw [hm] at hsum2
          omega
    rw [Nat.mul_add, Nat.add_mod, hneg_mod, Nat.add_mod_mod]
  have hdist_eq : distMod N (g * (x + (N - y % N))) = distMod N ((g * x) % N + (N - (g * y) % N)) := by
    unfold distMod
    rw [hmod_diff]
  rw [hdist_eq]
  have hrx : (g * x) % N < N := Nat.mod_lt (g * x) hN
  have hry : (g * y) % N < N := Nat.mod_lt (g * y) hN
  unfold distMod at hx hy ⊢
  unfold boxIdx at hbox
  dsimp only at hx hy hbox ⊢
  have hclose : ((g * x) % N <= (g * y) % N ∧ (g * y) % N - (g * x) % N <= rho) ∨
                ((g * y) % N <= (g * x) % N ∧ (g * x) % N - (g * y) % N <= rho) := by
    by_cases h1x : (g * x) % N <= rho
    · by_cases h1y : (g * y) % N <= rho
      · omega
      · simp [h1x, h1y] at hbox
        split at hbox
        · omega
        · split at hbox <;> omega
    · by_cases h1y : (g * y) % N <= rho
      · simp [h1x, h1y] at hbox
        split at hbox
        · omega
        · split at hbox <;> omega
      · by_cases h2x : (g * x) % N <= 2 * rho
        · by_cases h2y : (g * y) % N <= 2 * rho
          · omega
          · simp [h1x, h1y, h2x, h2y] at hbox
            split at hbox <;> omega
        · by_cases h2y : (g * y) % N <= 2 * rho
          · simp [h1x, h1y, h2x, h2y] at hbox
            split at hbox <;> omega
          · by_cases h3x : N - (g * x) % N <= rho
            · by_cases h3y : N - (g * y) % N <= rho
              · omega
              · simp [h1x, h1y, h2x, h2y, h3x, h3y] at hbox
            · by_cases h3y : N - (g * y) % N <= rho
              · simp [h1x, h1y, h2x, h2y, h3x, h3y] at hbox
              · split at hx <;> split at hy <;> omega
  by_cases hsum : (g * x) % N + (N - (g * y) % N) < N
  · rw [Nat.mod_eq_of_lt hsum]
    split <;> omega
  · have hm : ((g * x) % N + (N - (g * y) % N)) % N = (g * x) % N + (N - (g * y) % N) - N :=
      mod_eq_sub_of_ge_lt (by omega) (by omega)
    rw [hm]
    split <;> omega


/-- Lifting `same_boxIdx_sub_le` to an entire frequency list `Gamma`. -/
theorem same_boxCode_sub_inBohr (N rho : Nat) (Gamma : List Nat) (x y : Nat) (hN : 0 < N)
    (hx : inBohr N Gamma (2 * rho) x = true)
    (hy : inBohr N Gamma (2 * rho) y = true)
    (hbox : boxCode N rho Gamma x = boxCode N rho Gamma y) :
    inBohr N Gamma rho ((x + (N - y % N)) % N) = true := by
  rw [inBohr_mod, inBohr_iff]
  rw [inBohr_iff] at hx hy
  intro g hg
  have hbg := boxCode_eq_imp_forall N rho Gamma x y hbox g hg
  exact same_boxIdx_sub_le N rho g x y hN (hx g hg) (hy g hg) hbg


/-! ### Part 3B: Pure `Nat` Counting Injection & Partition Sum Lemmas -/


/-- Exact finite sum `∑_{c < B} F(c)` over `Nat`. -/
def finSum (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => finSum F k + F k


theorem finSum_le_mul (F : Nat → Nat) (C : Nat) :
    ∀ B, (∀ c, c < B → F c <= C) → finSum F B <= B * C
  | 0, _ => by simp [finSum]
  | B + 1, hle => by
    simp only [finSum, Nat.succ_mul]
    exact Nat.add_le_add (finSum_le_mul F C B (fun c hc => hle c (Nat.lt_succ_of_lt hc)))
                         (hle B (Nat.lt_succ_self B))


theorem finSum_add (F G : Nat → Nat) :
    ∀ B, finSum (fun c => F c + G c) B = finSum F B + finSum G B
  | 0 => by simp [finSum]
  | B + 1 => by
    simp only [finSum]
    rw [finSum_add F G B]
    omega


theorem finSum_indicator_eq_one (c0 : Nat) :
    ∀ B, c0 < B → finSum (fun c => if c0 == c then 1 else 0) B = 1
  | 0, h => absurd h (Nat.not_lt_zero c0)
  | B + 1, h => by
    simp only [finSum]
    by_cases heq : c0 = B
    · have hzero : ∀ c, c < B → (if c0 == c then 1 else 0) = 0 := by
        intro c hc
        have hne : (c0 == c) = false := by
          simp
          omega
        simp [hne]
      have hzsum : finSum (fun c => if c0 == c then 1 else 0) B <= B * 0 :=
        finSum_le_mul _ 0 B (fun c hc => by rw [hzero c hc]; exact Nat.le_refl 0)
      simp [heq] at hzsum ⊢
      omega
    · have hlt : c0 < B := by omega
      have hne : (c0 == B) = false := by
        simp
        omega
      rw [finSum_indicator_eq_one c0 B hlt, hne]
      simp


/-- Partitioning `countBelow p k` by any key function `key : Nat → Nat` with `key x < B`. -/
theorem countBelow_eq_finSum_buckets (p : Nat → Bool) (key : Nat → Nat) (B : Nat)
    (hB : ∀ x, key x < B) :
    ∀ k, countBelow p k = finSum (fun c => countBelow (fun x => p x && (key x == c)) k) B
  | 0 => by
    have hz : finSum (fun _ => 0) B <= B * 0 := finSum_le_mul _ 0 B (fun _ _ => Nat.le_refl 0)
    simp [countBelow] at hz ⊢
    omega
  | k + 1 => by
    simp only [countBelow]
    rw [countBelow_eq_finSum_buckets p key B hB k]
    have hstep :
        finSum (fun c => countBelow (fun x => p x && (key x == c)) k +
                         if (p k && (key k == c)) then 1 else 0) B =
        finSum (fun c => countBelow (fun x => p x && (key x == c)) k) B +
        finSum (fun c => if (p k && (key k == c)) then 1 else 0) B :=
      finSum_add _ _ B
    rw [hstep]
    cases hpk : p k
    · simp
      have hz : finSum (fun _ => 0) B <= B * 0 := finSum_le_mul _ 0 B (fun _ _ => Nat.le_refl 0)
      omega
    · simp only [Bool.true_and]
      rw [finSum_indicator_eq_one (key k) B (hB k)]
      simp


/-- Modular shift rotation on `{0, ..., N - 1}` preserves `countBelow` exactly:
    `countBelow (fun x => q ((x + s) % N)) N = countBelow q N`. -/
theorem countBelow_shift_split (q : Nat → Bool) (N s : Nat) (hs : s <= N) :
    ∀ m, m <= N →
      countBelow (fun x => q ((x + s) % N)) m =
        if m <= N - s then countBelow (fun x => q (x + s)) m
        else countBelow (fun x => q (x + s)) (N - s) + countBelow q (m - (N - s))
  | 0, _ => by simp [countBelow]
  | m + 1, hm => by
    have ih := countBelow_shift_split q N s hs m (Nat.le_of_lt hm)
    simp only [countBelow]
    rw [ih]
    by_cases h1 : m + 1 <= N - s
    · have h2 : m <= N - s := by omega
      have hlt : m + s < N := by omega
      simp [h1, h2, Nat.mod_eq_of_lt hlt]
    · by_cases h2 : m <= N - s
      · have heq : m = N - s := by omega
        have hmod : (m + s) % N = 0 := by
          have hms : m + s = N := by omega
          rw [hms, Nat.mod_self]
        have hdiff : m + 1 - (N - s) = 1 := by omega
        simp only [h1, h2, ↓reduceIte, hmod, hdiff, countBelow]
        rw [heq]
        omega
      · have hmod : (m + s) % N = m + s - N :=
          mod_eq_sub_of_ge_lt (by omega) (by omega)
        have hdiff : m + 1 - (N - s) = (m - (N - s)) + 1 := by omega
        have hidx : m + s - N = m - (N - s) := by omega
        simp only [h1, h2, ↓reduceIte, hmod, hdiff, hidx, countBelow]
        omega


theorem countBelow_add_shift (q : Nat → Bool) (s : Nat) :
    ∀ k, countBelow q (s + k) = countBelow q s + countBelow (fun x => q (x + s)) k
  | 0 => by simp [countBelow]
  | k + 1 => by
    have heq : s + (k + 1) = (s + k) + 1 := by omega
    rw [heq]
    simp only [countBelow]
    rw [countBelow_add_shift q s k, Nat.add_comm s k, Nat.add_assoc]


theorem countBelow_mod_shift_eq (q : Nat → Bool) (N s : Nat) (hs : s <= N) :
    countBelow (fun x => q ((x + s) % N)) N = countBelow q N := by
  have h1 := countBelow_shift_split q N s hs N (Nat.le_refl N)
  rw [h1]
  by_cases hs0 : s = 0
  · subst hs0
    simp [Nat.sub_zero]
  · have hnot : ¬ (N <= N - s) := by omega
    have hdiff : N - (N - s) = s := by omega
    simp [hnot, hdiff]
    have h2 := countBelow_add_shift q s (N - s)
    have hsum : s + (N - s) = N := by omega
    rw [hsum] at h2
    omega


/-- Existence of a witness `y < k` whenever `countBelow p k > 0`. -/
theorem exists_of_countBelow_pos (p : Nat → Bool) :
    ∀ k, 0 < countBelow p k → ∃ y, y < k ∧ p y = true
  | 0, h => by simp [countBelow] at h
  | k + 1, h => by
    simp only [countBelow] at h
    cases hpk : p k
    · simp [hpk] at h
      match exists_of_countBelow_pos p k h with
      | ⟨y, hy, hp⟩ => exact ⟨y, Nat.lt_succ_of_lt hy, hp⟩
    · exact ⟨k, Nat.lt_succ_self k, hpk⟩


/-- Every single box `c` in `B(Gamma, 2*rho)` has cardinality `<= bohrCard N Gamma rho`. -/
theorem box_card_le_bohrCard (N rho : Nat) (Gamma : List Nat) (c : Nat) (hN : 0 < N) :
    countBelow (fun x => inBohr N Gamma (2 * rho) x && (boxCode N rho Gamma x == c)) N <=
      bohrCard N Gamma rho := by
  by_cases hpos : 0 < countBelow (fun x => inBohr N Gamma (2 * rho) x && (boxCode N rho Gamma x == c)) N
  · match exists_of_countBelow_pos _ N hpos with
    | ⟨y0, _, hy0⟩ =>
      have hy_bohr : inBohr N Gamma (2 * rho) y0 = true := by
        cases h1 : inBohr N Gamma (2 * rho) y0 <;> simp [h1] at hy0
        rfl
      have hy_box : boxCode N rho Gamma y0 = c := by
        cases h1 : inBohr N Gamma (2 * rho) y0 <;> simp [h1] at hy0
        exact hy0
      let s := N - y0 % N
      have hs : s <= N := Nat.sub_le N (y0 % N)
      have hmono :
          countBelow (fun x => inBohr N Gamma (2 * rho) x && (boxCode N rho Gamma x == c)) N <=
          countBelow (fun x => inBohr N Gamma rho ((x + s) % N)) N := by
        apply countBelow_mono
        intro x hx
        have hx_bohr : inBohr N Gamma (2 * rho) x = true := by
          cases h1 : inBohr N Gamma (2 * rho) x <;> simp [h1] at hx
          rfl
        have hx_box : boxCode N rho Gamma x = c := by
          cases h1 : inBohr N Gamma (2 * rho) x <;> simp [h1] at hx
          exact hx
        exact same_boxCode_sub_inBohr N rho Gamma x y0 hN hx_bohr hy_bohr (by rw [hx_box, hy_box])
      rw [countBelow_mod_shift_eq (inBohr N Gamma rho) N s hs] at hmono
      exact hmono
  · omega


/-- **EXACT UNCONDITIONAL BOHR DOUBLING THEOREM**:
    For every `N > 0`, every frequency list `Gamma`, and every radius `rho`:
      `|B(Gamma, 2 * rho)| <= 4 ^ Gamma.length * |B(Gamma, rho)|`. -/
theorem bohrCard_double_le (N rho : Nat) (Gamma : List Nat) (hN : 0 < N) :
    bohrCard N Gamma (2 * rho) <= 4 ^ Gamma.length * bohrCard N Gamma rho := by
  unfold bohrCard
  rw [countBelow_eq_finSum_buckets (inBohr N Gamma (2 * rho)) (boxCode N rho Gamma)
        (4 ^ Gamma.length) (boxCode_lt_pow N rho Gamma) N]
  exact finSum_le_mul _ (bohrCard N Gamma rho) (4 ^ Gamma.length)
    (fun c _ => box_card_le_bohrCard N rho Gamma c hN)


/-! ### Part 4: Unconditional Two-Sided Bourgain Regular Bohr Set Existence -/


theorem telescoping_pow_le (f : Nat → Nat) (a b : Nat) :
    ∀ K, (∀ i, i < K → f i * a <= f (i + 1) * b) → f 0 * a ^ K <= f K * b ^ K
  | 0, _ => by simp
  | K + 1, hstep => by
    have ih := telescoping_pow_le f a b K (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep K (Nat.lt_succ_self K)
    calc
      f 0 * a ^ (K + 1)
          = (f 0 * a ^ K) * a := by rw [Nat.pow_succ, Nat.mul_assoc]
      _   <= (f K * b ^ K) * a := Nat.mul_le_mul_right a ih
      _   = (f K * a) * b ^ K := by rw [Nat.mul_right_comm]
      _   <= (f (K + 1) * b) * b ^ K := Nat.mul_le_mul_right (b ^ K) hlast
      _   = f (K + 1) * b ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm (b ^ K) b, Nat.mul_assoc]


theorem mult_pigeonhole_exists (f : Nat → Nat) (K M a b : Nat)
    (h0 : 0 < f 0) (hbound : f K <= M * f 0) (hgap : M * b ^ K < a ^ K) :
    ∃ i, i < K ∧ f (i + 1) * b < f i * a := by
  by_cases hex : ∃ i, i < K ∧ f (i + 1) * b < f i * a
  · exact hex
  · exfalso
    have hall : ∀ i, i < K → f i * a <= f (i + 1) * b := by
      intro i hi
      by_cases hlt : f (i + 1) * b < f i * a
      · exact absurd ⟨i, hi, hlt⟩ hex
      · omega
    have htele := telescoping_pow_le f a b K hall
    have hup : f K * b ^ K <= (M * f 0) * b ^ K := Nat.mul_le_mul_right (b ^ K) hbound
    have hstrict : (M * f 0) * b ^ K < f 0 * a ^ K := by
      rw [Nat.mul_comm M (f 0), Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hgap h0
    omega


/-- **MAIN UNCONDITIONAL THEOREM (Self-Contained Single-Step Bourgain Regular Bohr Existence)**:
    No external doubling assumption `hbound` is needed.
    Given ANY `N > 0`, `Gamma : List Nat`, base radius `r0`, step `delta`, count `K` with
    `2 * K * delta <= r0`, and regularity ratio `b <= a` satisfying
    `4 ^ Gamma.length * b ^ K < a ^ K`, there exists a center radius
    `rho = r0 + (2 * i + 1) * delta` (`i < K`, so `rho ∈ [r0, 2*r0]`)
    satisfying all three two-sided fixed-step regularity bounds simultaneously. -/
theorem bourgain_regular_bohr_unconditional
    (N : Nat) (hN : 0 < N) (Gamma : List Nat) (r0 delta K a b : Nat)
    (hba : b <= a)
    (hspan : 2 * K * delta <= r0)
    (hgap : 4 ^ Gamma.length * b ^ K < a ^ K) :
    ∃ i, i < K ∧
      let rho := r0 + (2 * i + 1) * delta
      bohrCard N Gamma (rho + delta) * b < bohrCard N Gamma rho * a ∧
      bohrCard N Gamma rho * b < bohrCard N Gamma (rho - delta) * a ∧
      (bohrCard N Gamma (rho + delta) - bohrCard N Gamma (rho - delta)) * b <
        bohrCard N Gamma rho * (a - b) := by
  have hbound : bohrCard N Gamma (r0 + 2 * K * delta) <= 4 ^ Gamma.length * bohrCard N Gamma r0 := by
    have hle_2r : r0 + 2 * K * delta <= 2 * r0 := by omega
    exact Nat.le_trans (bohrCard_mono hle_2r) (bohrCard_double_le N r0 Gamma hN)
  let f : Nat → Nat := fun j => bohrCard N Gamma (r0 + 2 * j * delta)
  have hf0 : 0 < f 0 := by
    simp only [f, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact bohrCard_pos hN Gamma r0
  have hfbound : f K <= 4 ^ Gamma.length * f 0 := by
    simp only [f, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact hbound
  match mult_pigeonhole_exists f K (4 ^ Gamma.length) a b hf0 hfbound hgap with
  | ⟨i, hi, hlt⟩ =>
  refine ⟨i, hi, ?_⟩
  dsimp only
  have hminus : (r0 + (2 * i + 1) * delta) - delta = r0 + 2 * i * delta := by
    have heq : r0 + (2 * i + 1) * delta = (r0 + 2 * i * delta) + delta := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [heq, Nat.add_sub_cancel]
  have hplus : (r0 + (2 * i + 1) * delta) + delta = r0 + 2 * (i + 1) * delta := by
    have h1 : (2 * i + 1) * delta + delta = (2 * i + 2) * delta := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [Nat.add_assoc, h1, h2]
  let rho := r0 + (2 * i + 1) * delta
  have hstep : bohrCard N Gamma (rho + delta) * b < bohrCard N Gamma (rho - delta) * a := by
    show bohrCard N Gamma ((r0 + (2 * i + 1) * delta) + delta) * b <
         bohrCard N Gamma ((r0 + (2 * i + 1) * delta) - delta) * a
    rw [hplus, hminus]
    exact hlt
  have hle_lo : bohrCard N Gamma (rho - delta) <= bohrCard N Gamma rho :=
    bohrCard_mono (Nat.sub_le rho delta)
  have hle_hi : bohrCard N Gamma rho <= bohrCard N Gamma (rho + delta) :=
    bohrCard_mono (Nat.le_add_right rho delta)
  have h1 : bohrCard N Gamma (rho + delta) * b < bohrCard N Gamma rho * a :=
    Nat.lt_of_lt_of_le hstep (Nat.mul_le_mul_right a hle_lo)
  have h2 : bohrCard N Gamma rho * b < bohrCard N Gamma (rho - delta) * a :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hle_hi) hstep
  have h3 : (bohrCard N Gamma (rho + delta) - bohrCard N Gamma (rho - delta)) * b <
            bohrCard N Gamma rho * (a - b) := by
    have hlo_hi : bohrCard N Gamma (rho - delta) <= bohrCard N Gamma (rho + delta) :=
      Nat.le_trans hle_lo hle_hi
    have hsub_mul : (bohrCard N Gamma (rho + delta) - bohrCard N Gamma (rho - delta)) * b =
                    bohrCard N Gamma (rho + delta) * b - bohrCard N Gamma (rho - delta) * b :=
      Nat.sub_mul _ _ _
    have hmul_sub : bohrCard N Gamma (rho - delta) * (a - b) =
                    bohrCard N Gamma (rho - delta) * a - bohrCard N Gamma (rho - delta) * b :=
      Nat.mul_sub_left_distrib _ _ _
    have hlt_lo : (bohrCard N Gamma (rho + delta) - bohrCard N Gamma (rho - delta)) * b <
                  bohrCard N Gamma (rho - delta) * (a - b) := by
      rw [hsub_mul, hmul_sub]
      have hge_b : bohrCard N Gamma (rho - delta) * b <= bohrCard N Gamma (rho + delta) * b :=
        Nat.mul_le_mul_right b hlo_hi
      have hge_a : bohrCard N Gamma (rho - delta) * b <= bohrCard N Gamma (rho - delta) * a :=
        Nat.mul_le_mul_left _ hba
      omega
    exact Nat.lt_of_lt_of_le hlt_lo (Nat.mul_le_mul_right (a - b) hle_lo)
  exact ⟨h1, h2, h3⟩


/-! ### Part 5: General Parameter Nonvacuity Witness -/


private theorem nat_bernoulli_succ (b : Nat) :
    ∀ n, b ^ (n + 1) + (n + 1) * b ^ n <= (b + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := nat_bernoulli_succ b n
    have hmul := Nat.mul_le_mul_right (b + 1) ih
    have hexp :
        b ^ (n + 2) + (n + 2) * b ^ (n + 1) <=
          (b ^ (n + 1) + (n + 1) * b ^ n) * (b + 1) := by
      have h1 : (b ^ (n + 1) + (n + 1) * b ^ n) * (b + 1) =
          b ^ (n + 1) * b + b ^ (n + 1) + ((n + 1) * b ^ n * b + (n + 1) * b ^ n) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
      have h2 : b ^ (n + 1) * b = b ^ (n + 2) := (Nat.pow_succ b (n + 1)).symm
      have h3 : (n + 1) * b ^ n * b = (n + 1) * b ^ (n + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      have h4 : (n + 2) * b ^ (n + 1) = (n + 1) * b ^ (n + 1) + b ^ (n + 1) := by
        rw [Nat.succ_mul]
      rw [h1, h2, h3, h4]
      omega
    exact Nat.le_trans hexp (by rwa [← Nat.pow_succ] at hmul)


private theorem pow_le_pow_left_nat {x y : Nat} (hxy : x <= y) :
    ∀ t, x ^ t <= y ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat hxy t) hxy


private theorem four_pow_lt_two_pow_succ :
    ∀ d, 4 ^ d < 2 ^ (2 * d + 1)
  | 0 => by simp
  | d + 1 => by
    have ih := four_pow_lt_two_pow_succ d
    have h4 : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
    have h2 : 2 ^ (2 * (d + 1) + 1) = 2 ^ (2 * d + 1) * 4 := by
      have he : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
      rw [he, Nat.pow_add]
    rw [h4, h2]
    omega


/-- General nonvacuity of `bourgain_regular_bohr_unconditional`:
    For EVERY modulus `N > 0`, EVERY frequency list `Gamma`, EVERY step `delta`,
    and EVERY rational regularity ratio `a / b > 1` (`0 < b < a`), explicit
    parameters `K = b * (2 * Gamma.length + 1)` and `r0 = 2 * K * delta`
    satisfy all parameter hypotheses of `bourgain_regular_bohr_unconditional`. -/
theorem nonvacuity_bourgain_regular_bohr
    (N : Nat) (hN : 0 < N) (Gamma : List Nat) (delta a b : Nat)
    (hb : 0 < b) (hba : b < a) :
    ∃ r0 K,
      0 < N ∧ b <= a ∧ 2 * K * delta <= r0 ∧ 4 ^ Gamma.length * b ^ K < a ^ K := by
  cases b with
  | zero => omega
  | succ m =>
    let t := 2 * Gamma.length + 1
    let K := (m + 1) * t
    let r0 := 2 * K * delta
    refine ⟨r0, K, hN, Nat.le_of_lt hba, Nat.le_refl _, ?_⟩
    have hbern : 2 * (m + 1) ^ (m + 1) <= (m + 2) ^ (m + 1) := by
      have h1 : (m + 1) ^ (m + 1) + (m + 1) * (m + 1) ^ m <= (m + 2) ^ (m + 1) :=
        nat_bernoulli_succ (m + 1) m
      have h2 : (m + 1) * (m + 1) ^ m = (m + 1) ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2] at h1
      omega
    have hpow : (2 * (m + 1) ^ (m + 1)) ^ t <= ((m + 2) ^ (m + 1)) ^ t :=
      pow_le_pow_left_nat hbern t
    have hlhs : (2 * (m + 1) ^ (m + 1)) ^ t = 2 ^ t * (m + 1) ^ ((m + 1) * t) := by
      rw [Nat.mul_pow, Nat.pow_mul]
    have hrhs : ((m + 2) ^ (m + 1)) ^ t = (m + 2) ^ ((m + 1) * t) :=
      (Nat.pow_mul (m + 2) (m + 1) t).symm
    have hle_a : (m + 2) ^ ((m + 1) * t) <= a ^ ((m + 1) * t) :=
      pow_le_pow_left_nat (by omega) ((m + 1) * t)
    have h4lt : 4 ^ Gamma.length < 2 ^ t := four_pow_lt_two_pow_succ Gamma.length
    have hpos : 0 < (m + 1) ^ ((m + 1) * t) := Nat.pow_pos (Nat.succ_pos m)
    have hstrict : 4 ^ Gamma.length * (m + 1) ^ ((m + 1) * t) <
                   2 ^ t * (m + 1) ^ ((m + 1) * t) :=
      Nat.mul_lt_mul_of_pos_right h4lt hpos
    rw [hlhs, hrhs] at hpow
    exact Nat.lt_of_lt_of_le hstrict (Nat.le_trans hpow hle_a)


end Erdos142.RegularBohr
