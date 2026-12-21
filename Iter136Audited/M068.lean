set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M068: 4-Player NOF Communication to 3D-Corners Reduction (`Exactly-0 mod N`)

- **Original extract:** `S1_Corners3D_NOF_ReductionCore.lean` (Iteration 1–136 corpus, Module 68)
- **Namespace:** `Erdos142.S1Corners3DNOFReduction`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

- **Erdős Problem #142 remains OPEN worldwide.** Nothing in this module proves a new
  asymptotic upper bound on `r_k(N)` or 3D-corner-free density, nor resolves Erdős #142.
- **What IS proved here (machine-checked in standalone zero-Mathlib Lean 4.36.0 Core):**
  1. Finite natural-number sum algebra (`natFinSum_*`) and modular additive inverse
     (`negMod_*`) on `Z / N Z`.
  2. **Chandra–Furst–Lipton 4-Player NOF Leaf Theorem (`nof4_monochromatic_leaf_is_3d_corner_free`):**
     for every `N > 0` and every `1`-monochromatic 4-player cylinder intersection `C`
     for `Exactly-0 mod N` on `(Z / N Z)^4`, its 3D slice
     `slice3D N C = {(x, y, z) : (-(x + y + z) mod N, x, y, z) ∈ C}` on `(Z / N Z)^3`
     is 3D-corner-free.
  3. **Exact 4-Player NOF Communication Lower Bound from 3D Corners
     (`s1_nof4_exact_sum_lb_from_3d_corners`):** conditional on an external upper bound
     `∀ A, Is3DCornerFreeZ N A → card3D N A ≤ R_3`, every deterministic `c`-bit
     4-player NOF protocol `P : NOF4Protocol N c` solving `Exactly-0 mod N` satisfies
     `N * N * N ≤ 2 ^ c * R_3`.
  4. **Exact Diagonal Hyperplane Tightness Calibration (`s1_3d_corners_hyperplane_card_lb`,
     `s1_3d_corners_ub_ge_sq`):** for every `N > 0`, the diagonal hyperplane
     `diagPlane3D N = {(x, y, z) : (x + y + z) % N = 0}` is 3D-corner-free and has
     exact cardinality `N * N`, so any valid upper bound satisfies `N * N ≤ R_3`.
  5. **General Nonvacuity Witness (`hyperplaneNOF4Protocol`, `card3D_le_cube`,
     `nonvacuity_s1_nof4_exact_sum_lb_from_3d_corners`):** for every `N > 0` and every
     `c` with `N ≤ 2 ^ c`, an explicit deterministic `c`-bit 4-player NOF protocol
     exists and jointly satisfies all hypotheses of `s1_nof4_exact_sum_lb_from_3d_corners`.
- **Audit findings & raw-vs-audited distinction:** Zero mathematical defects were found
  in any of the 11 original theorem statements; all 11 original statements are proved
  verbatim without weakening. The unedited draft extract failed Lean 4.36.0 Core
  compilation purely due to tactic-script issues (`natFinSum_swap` zero-case rewrite,
  unparameterized `← Nat.add_mod` matching the outer sum, `simp` rewriting both sides of
  a coverage inequality into a `Bool.and`/`And` mismatch, a missing `Nat.mod_mod`, `simp`
  rewrite ordering in `hcon`, and `subst` on a `let`-bound variable `z0`), together with
  two unused `simp` argument warnings.
-/

namespace Erdos142.S1Corners3DNOFReduction

/-! ### Part 1: Finite Sums, 3D-Corner-Freeness & 4-Player NOF Cylinder Intersections -/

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

/-- Modular additive inverse `negMod N u = (N - u % N) % N` on `Z/NZ`. -/
def negMod (N u : Nat) : Nat := (N - u % N) % N

theorem negMod_lt (N : Nat) (hN : 0 < N) (u : Nat) : negMod N u < N := Nat.mod_lt _ hN

theorem negMod_add_self (N : Nat) (hN : 0 < N) (u : Nat) : (negMod N u + u) % N = 0 := by
  unfold negMod
  have hu := Nat.mod_lt u hN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he : N - u % N + u = (u / N + 1) * N := by
    have hdiv := Nat.div_add_mod u N
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u / N) N]
    omega
  rw [he, Nat.mul_mod_left]

theorem negMod_mod (N u : Nat) : negMod N (u % N) = negMod N u := by
  unfold negMod
  simp

private theorem add3_mod_left (N a b c : Nat) :
    (a % N + b + c) % N = (a + b + c) % N := by
  rw [Nat.add_mod (a % N + b) c, Nat.add_mod (a % N) b, Nat.mod_mod,
      ← Nat.add_mod a b, ← Nat.add_mod (a + b) c]

private theorem add3_mod_mid (N a b c : Nat) :
    (a + b % N + c) % N = (a + b + c) % N := by
  rw [Nat.add_mod (a + b % N) c, Nat.add_mod a (b % N), Nat.mod_mod,
      ← Nat.add_mod a b, ← Nat.add_mod (a + b) c]

private theorem add3_mod_right (N a b c : Nat) :
    (a + b + c % N) % N = (a + b + c) % N := by
  rw [Nat.add_mod (a + b) (c % N), Nat.mod_mod, ← Nat.add_mod (a + b) c]

/-- A subset `A ⊆ (Z/NZ)^3` is **3D-corner-free** iff there exist NO `x, y, z < N` and `0 < d < N`
    with `(x, y, z), (x+d, y, z), (x, y+d, z), (x, y, z+d) ∈ A`. -/
def Is3DCornerFreeZ (N : Nat) (A : Nat → Nat → Nat → Bool) : Prop :=
  ∀ x y z d, x < N → y < N → z < N → 0 < d → d < N →
    A x y z = true → A ((x + d) % N) y z = true → A x ((y + d) % N) z = true → A x y ((z + d) % N) = true → False

def card3D (N : Nat) (A : Nat → Nat → Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun y => natFinSum (fun z => if A x y z then 1 else 0) N) N) N

theorem card3D_le_cube (N : Nat) (A : Nat → Nat → Nat → Bool) :
    card3D N A <= N * N * N := by
  unfold card3D
  have h1 := natFinSum_mono N (fun x _ =>
    natFinSum_mono N (fun y _ =>
      natFinSum_mono N (fun z _ =>
        show (if A x y z then 1 else 0) <= 1 by cases A x y z <;> simp)))
  simp only [natFinSum_const, Nat.mul_one] at h1
  rw [← Nat.mul_assoc] at h1
  exact h1

/-- A 4-player Number-On-Forehead (NOF) cylinder intersection `C = E1 ∩ E2 ∩ E3 ∩ E4` on `(Z/NZ)^4`:
    Player `i` sees the 3 coordinates other than coordinate `i`. -/
structure Cylinder4 where
  E1 : Nat → Nat → Nat → Bool  -- depends on (x, y, z), blind to w
  E2 : Nat → Nat → Nat → Bool  -- depends on (w, y, z), blind to x
  E3 : Nat → Nat → Nat → Bool  -- depends on (w, x, z), blind to y
  E4 : Nat → Nat → Nat → Bool  -- depends on (w, x, y), blind to z

def Cylinder4.mem (C : Cylinder4) (w x y z : Nat) : Bool :=
  C.E1 x y z && C.E2 w y z && C.E3 w x z && C.E4 w x y

/-- A cylinder `C` is `1`-monochromatic for `Exactly-0 mod N` iff every `(w, x, y, z) ∈ C` sums to `0 mod N`. -/
def IsOneMono (N : Nat) (C : Cylinder4) : Prop :=
  ∀ w x y z, w < N → x < N → y < N → z < N → C.mem w x y z = true → (w + x + y + z) % N = 0

/-- Projection of a `1`-monochromatic cylinder onto the 3D slice `w = -(x + y + z) mod N`. -/
def slice3D (N : Nat) (C : Cylinder4) (x y z : Nat) : Bool :=
  C.mem (negMod N (x + y + z)) x y z

/-! ### Part 2: Exact Chandra–Furst–Lipton 4-Player NOF → 3D-Corners Reduction -/

/-- **MAIN OP-17 / S1 THEOREM 1 (EXACT 4-PLAYER NOF MONOCHROMATIC LEAF ⇒ 3D-CORNER-FREE):**
    For EVERY `N > 0` and EVERY `1`-monochromatic 4-player cylinder intersection `C` for `Exactly-0 mod N`,
    its 3D slice `slice3D N C ⊆ (Z/NZ)^3` is **3D-CORNER-FREE**. -/
theorem nof4_monochromatic_leaf_is_3d_corner_free (N : Nat) (hN : 0 < N) (C : Cylinder4)
    (hmono : IsOneMono N C) :
    Is3DCornerFreeZ N (slice3D N C) := by
  intro x y z d hx hy hz hd_pos hd_lt h0 hx1 hy1 hz1
  let w := negMod N (x + y + z + d)
  have hw_lt : w < N := negMod_lt N hN _
  -- Check that `negMod N ((x + d) % N + y + z) = w`, and similarly for `y` and `z`.
  have hw_x : negMod N ((x + d) % N + y + z) = w := by
    unfold w negMod
    have hm : ((x + d) % N + y + z) % N = (x + y + z + d) % N := by
      rw [add3_mod_left]
      congr 1
      omega
    rw [hm]
  have hw_y : negMod N (x + (y + d) % N + z) = w := by
    unfold w negMod
    have hm : (x + (y + d) % N + z) % N = (x + y + z + d) % N := by
      rw [add3_mod_mid]
      congr 1
      omega
    rw [hm]
  have hw_z : negMod N (x + y + (z + d) % N) = w := by
    unfold w negMod
    have hm : (x + y + (z + d) % N) % N = (x + y + z + d) % N := by
      rw [add3_mod_right]
      congr 1
      omega
    rw [hm]
  -- Extract the 4 cylinder memberships at `(w, x, y, z)` from the 4 corner points.
  unfold slice3D Cylinder4.mem at h0 hx1 hy1 hz1
  have hE1 : C.E1 x y z = true := by
    have h0a := (Bool.and_eq_true _ _).mp h0
    have h0b := (Bool.and_eq_true _ _).mp h0a.1
    exact ((Bool.and_eq_true _ _).mp h0b.1).1
  have hE2 : C.E2 w y z = true := by
    rw [hw_x] at hx1
    have hxa := (Bool.and_eq_true _ _).mp hx1
    have hxb := (Bool.and_eq_true _ _).mp hxa.1
    exact ((Bool.and_eq_true _ _).mp hxb.1).2
  have hE3 : C.E3 w x z = true := by
    rw [hw_y] at hy1
    have hya := (Bool.and_eq_true _ _).mp hy1
    exact ((Bool.and_eq_true _ _).mp hya.1).2
  have hE4 : C.E4 w x y = true := by
    rw [hw_z] at hz1
    exact ((Bool.and_eq_true _ _).mp hz1).2
  have hmem : C.mem w x y z = true := by
    unfold Cylinder4.mem
    simp [hE1, hE2, hE3, hE4]
  -- By `1`-monochromaticity, `(w + x + y + z) % N = 0`; but `(w + x + y + z + d) % N = 0`, forcing `d % N = 0`.
  have hsum0 : (w + x + y + z) % N = 0 := hmono w x y z hw_lt hx hy hz hmem
  have hsum_d : (w + (x + y + z + d)) % N = 0 := negMod_add_self N hN (x + y + z + d)
  have hre : w + (x + y + z + d) = (w + x + y + z) + d := by omega
  rw [hre, Nat.add_mod, hsum0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd_lt] at hsum_d
  omega

/-- Deterministic 4-Player NOF Protocol of cost `c` bits solving `Exactly-0 mod N`:
    given by `2^c` leaves `τ < 2^c` with boolean output `out τ` and cylinder `leaf τ`,
    such that every `1`-output leaf is `1`-monochromatic and every `1`-input is covered by some `1`-leaf. -/
structure NOF4Protocol (N c : Nat) where
  leaf : Nat → Cylinder4
  out  : Nat → Bool
  hmono : ∀ τ, τ < 2 ^ c → out τ = true → IsOneMono N (leaf τ)
  hcov  : ∀ x y z, x < N → y < N → z < N →
            ∃ τ, τ < 2 ^ c ∧ out τ = true ∧ (leaf τ).mem (negMod N (x + y + z)) x y z = true

/-- **MAIN OP-17 / S1 THEOREM 2 (EXACT 4-PLAYER NOF COMMUNICATION LOWER BOUND FROM 3D CORNERS):**
    If EVERY 3D-corner-free subset `A ⊆ (Z/NZ)^3` has `|A| <= R_3`, then ANY deterministic 4-player NOF
    protocol computing `Exactly-0 mod N` in `c` bits satisfies:
      `N^3 <= 2^c * R_3`. -/
theorem s1_nof4_exact_sum_lb_from_3d_corners (N c R_3 : Nat) (hN : 0 < N)
    (P : NOF4Protocol N c)
    (hcorner_ub : ∀ A : Nat → Nat → Nat → Bool, Is3DCornerFreeZ N A → card3D N A <= R_3) :
    N * N * N <= 2 ^ c * R_3 := by
  -- Step 1: Every `(x, y, z) ∈ (Z/NZ)^3` is covered by at least one `1`-leaf `τ < 2^c`, so
  --   `1 <= ∑_{τ < 2^c} (if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0)`.
  have hcov_pt : ∀ x y z, x < N → y < N → z < N →
      1 <= natFinSum (fun τ => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) (2 ^ c) := by
    intro x y z hx hy hz
    match P.hcov x y z hx hy hz with
    | ⟨τ0, hτ0, hout0, hmem0⟩ =>
      have hge : ∀ k, τ0 < k → (if P.out τ0 && slice3D N (P.leaf τ0) x y z then 1 else 0) <=
                               natFinSum (fun τ => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) k := by
        intro k
        induction k with
        | zero =>
          intro h
          omega
        | succ q ih =>
          intro hq
          simp only [natFinSum]
          by_cases heq : τ0 = q
          · subst heq
            omega
          · have hprev := ih (by omega)
            omega
      have h1 := hge (2 ^ c) hτ0
      have hval : (if P.out τ0 && slice3D N (P.leaf τ0) x y z then 1 else 0) = 1 := by
        unfold slice3D
        simp [hout0, hmem0]
      rw [hval] at h1
      exact h1
  -- Step 2: Sum over `(x, y, z) ∈ (Z/NZ)^3` and swap `∑_{x,y,z}` with `∑_{τ < 2^c}`.
  have hsum_lb : N * N * N <=
      natFinSum (fun x => natFinSum (fun y => natFinSum (fun z =>
        natFinSum (fun τ => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) (2 ^ c)) N) N) N := by
    have hs := natFinSum_mono N (fun x hx => natFinSum_mono N (fun y hy => natFinSum_mono N (fun z hz => hcov_pt x y z hx hy hz)))
    simp only [natFinSum_const, Nat.mul_one] at hs
    rw [← Nat.mul_assoc] at hs
    exact hs
  have hswap :
      natFinSum (fun x => natFinSum (fun y => natFinSum (fun z =>
        natFinSum (fun τ => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) (2 ^ c)) N) N) N =
      natFinSum (fun τ => if P.out τ then card3D N (slice3D N (P.leaf τ)) else 0) (2 ^ c) := by
    -- Swap `τ` out across `z`, then `y`, then `x`.
    have hz : ∀ x y, x < N → y < N →
        natFinSum (fun z => natFinSum (fun τ => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) (2 ^ c)) N =
        natFinSum (fun τ => natFinSum (fun z => if P.out τ && slice3D N (P.leaf τ) x y z then 1 else 0) N) (2 ^ c) :=
      fun x y _ _ => natFinSum_swap _ N (2 ^ c)
    rw [natFinSum_congr N (fun x hx => natFinSum_congr N (fun y hy => hz x y hx hy))]
    rw [natFinSum_congr N (fun x _ => natFinSum_swap _ N (2 ^ c)), natFinSum_swap]
    apply natFinSum_congr (2 ^ c)
    intro τ _
    cases P.out τ
    · simp only [Bool.false_and]
      simp [natFinSum_zero]
    · simp only [Bool.true_and, ite_true]
      rfl
  -- Step 3: Bound EVERY `1`-leaf by `R_3` via `nof4_monochromatic_leaf_is_3d_corner_free`.
  have hleaf_ub : ∀ τ, τ < 2 ^ c →
      (if P.out τ then card3D N (slice3D N (P.leaf τ)) else 0) <= R_3 := by
    intro τ hτ
    cases hout : P.out τ
    · simp
    · simp only [ite_true]
      exact hcorner_ub (slice3D N (P.leaf τ)) (nof4_monochromatic_leaf_is_3d_corner_free N hN (P.leaf τ) (P.hmono τ hτ hout))
  have htot_ub := natFinSum_mono (2 ^ c) hleaf_ub
  rw [natFinSum_const] at htot_ub
  rw [hswap] at hsum_lb
  exact Nat.le_trans hsum_lb htot_ub

/-! ### Part 3: Exact Tightness Calibration & Nonvacuity of the Reduction -/

def diagPlane3D (N x y z : Nat) : Bool := decide ((x + y + z) % N = 0)

/-- **MAIN OP-17 / S1 THEOREM 3 (EXACT DIAGONAL HYPERPLANE 3D-CORNER-FREE LOWER BOUND `r_{c3}(N) >= N^2`):** -/
theorem s1_3d_corners_hyperplane_card_lb (N : Nat) (hN : 0 < N) :
    Is3DCornerFreeZ N (diagPlane3D N) ∧ card3D N (diagPlane3D N) = N * N := by
  constructor
  · intro x y z d _ _ _ hd_pos hd_lt h0 hx1 _ _
    unfold diagPlane3D at h0 hx1
    have e0 : (x + y + z) % N = 0 := of_decide_eq_true h0
    have e1 : ((x + d) % N + y + z) % N = 0 := of_decide_eq_true hx1
    have hre : ((x + d) % N + y + z) % N = ((x + y + z) + d) % N := by
      rw [add3_mod_left]
      congr 1
      omega
    rw [hre, Nat.add_mod, e0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd_lt] at e1
    omega
  · unfold card3D diagPlane3D
    have hz : ∀ x y, x < N → y < N →
        natFinSum (fun z => if decide ((x + y + z) % N = 0) then 1 else 0) N = 1 := by
      intro x y _ _
      let z0 := negMod N (x + y)
      have hz0 : z0 < N := negMod_lt N hN (x + y)
      have huniq : ∀ z, z < N → ((x + y + z) % N = 0 ↔ z = z0) := by
        intro z hz
        constructor
        · intro h0
          have h1 : (z0 + (x + y + z)) % N = z0 % N := by
            rw [Nat.add_mod z0, h0, Nat.add_zero, Nat.mod_mod]
          have h2 : z0 + (x + y + z) = (z0 + (x + y)) + z := by omega
          rw [h2, Nat.add_mod _ z, negMod_add_self N hN (x + y), Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz0] at h1
          exact h1
        · intro heq
          subst heq
          rw [Nat.add_comm (x + y) z0]
          exact negMod_add_self N hN (x + y)
      have hcon : ∀ z, z < N → (if decide ((x + y + z) % N = 0) then 1 else 0) = if z = z0 then 1 else 0 := by
        intro z hz
        by_cases heq : z = z0
        · have h0 : (x + y + z) % N = 0 := (huniq z hz).mpr heq
          rw [h0]
          simp [heq]
        · have hne : (x + y + z) % N ≠ 0 := fun h0 => heq ((huniq z hz).mp h0)
          simp [heq, hne]
      rw [natFinSum_congr N hcon]
      exact natFinSum_indicator (fun _ => 1) z0 N hz0
    rw [natFinSum_congr N (fun x hx => natFinSum_congr N (fun y hy => hz x y hx hy))]
    simp only [natFinSum_const, Nat.mul_one]

/-- Immediate tightness corollary: any valid 3D-corner-free upper bound `R_3` on `(Z/NZ)^3`
    must satisfy `N * N <= R_3` (limiting the CFL reduction to `2^c >= N^3 / R_3 <= N`). -/
theorem s1_3d_corners_ub_ge_sq (N R_3 : Nat) (hN : 0 < N)
    (hcorner_ub : ∀ A : Nat → Nat → Nat → Bool, Is3DCornerFreeZ N A → card3D N A <= R_3) :
    N * N <= R_3 := by
  have hdiag := s1_3d_corners_hyperplane_card_lb N hN
  rw [← hdiag.2]
  exact hcorner_ub (diagPlane3D N) hdiag.1

/-- Explicit deterministic `c`-bit 4-player NOF protocol solving `Exactly-0 mod N` whenever `N <= 2^c`:
    Player 1 broadcasts `τ = -(x + y + z) mod N`, and Player 2 checks `w = τ`. -/
def hyperplaneNOF4Protocol (N c : Nat) (hN : 0 < N) (hc : N <= 2 ^ c) : NOF4Protocol N c where
  leaf τ :=
    { E1 := fun x y z => decide (negMod N (x + y + z) = τ)
      E2 := fun w _ _ => decide (w = τ)
      E3 := fun _ _ _ => true
      E4 := fun _ _ _ => true }
  out _ := true
  hmono := by
    intro τ _ _ w x y z _ _ _ _ hmem
    unfold Cylinder4.mem at hmem
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hmem
    rcases hmem with ⟨h1, h2⟩
    have hw : w = negMod N (x + y + z) := h2.trans h1.symm
    rw [hw]
    have hre : negMod N (x + y + z) + x + y + z = negMod N (x + y + z) + (x + y + z) := by omega
    rw [hre]
    exact negMod_add_self N hN (x + y + z)
  hcov := by
    intro x y z _ _ _
    refine ⟨negMod N (x + y + z), Nat.lt_of_lt_of_le (negMod_lt N hN (x + y + z)) hc, rfl, ?_⟩
    unfold Cylinder4.mem
    simp

/-- Nonvacuity witness for `s1_nof4_exact_sum_lb_from_3d_corners`: for every `N > 0` and
    `c` with `N <= 2^c`, the protocol and 3D-corner upper-bound hypotheses are jointly satisfiable. -/
theorem nonvacuity_s1_nof4_exact_sum_lb_from_3d_corners (N c : Nat) (hN : 0 < N) (hc : N <= 2 ^ c) :
    ∃ (P : NOF4Protocol N c) (R_3 : Nat),
      (∀ τ, τ < 2 ^ c → P.out τ = true → Is3DCornerFreeZ N (slice3D N (P.leaf τ))) ∧
      (∀ A : Nat → Nat → Nat → Bool, Is3DCornerFreeZ N A → card3D N A <= R_3) ∧
      N * N * N <= 2 ^ c * R_3 := by
  let P := hyperplaneNOF4Protocol N c hN hc
  have hleaves : ∀ τ, τ < 2 ^ c → P.out τ = true → Is3DCornerFreeZ N (slice3D N (P.leaf τ)) :=
    fun τ hτ hout => nof4_monochromatic_leaf_is_3d_corner_free N hN (P.leaf τ) (P.hmono τ hτ hout)
  have hub : ∀ A : Nat → Nat → Nat → Bool, Is3DCornerFreeZ N A → card3D N A <= N * N * N :=
    fun A _ => card3D_le_cube N A
  exact ⟨P, N * N * N, hleaves, hub, s1_nof4_exact_sum_lb_from_3d_corners N c (N * N * N) hN P hub⟩

end Erdos142.S1Corners3DNOFReduction
