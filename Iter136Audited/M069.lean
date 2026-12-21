set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M069 — Discrete Binomial Heat Flow, Dirichlet Dissipation, and Smoothed Rényi-2 Contraction on `Z/NZ`

- **Original atlas filename:** `S2_ZPFR_SmoothedGaussian_Core.lean`
- **Namespace:** `Erdos142.S2ZPFRSmoothedGaussian`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic-elaboration and syntax issues (single-line `by ...; ...`
chaining in `intFinSum_split`, `int_sq_nonneg`, and `s2_interval_boundary_dirichlet_eq_2`;
an over-broad `conv` rewrite of `N` and a mismatched `Nat.mod_mod` rewrite in
`intFinSum_mod_add_eq`; dead intermediate rewrite lines and missing beta-reduction before
`omega` in `heatStep_diffConv_comm`; and an unspecialized induction hypothesis and
unresolved metavariables in `s2_interval_boundary_dirichlet_eq_2`). No mathematical
defects were found in any of the 22 original theorem statements. All 22 original public
theorems are proved verbatim without weakening in standalone zero-import Lean 4.36.0 Core.

**Exact formal boundary:** This module unconditionally formalizes exact integer finite
sums and modular translation invariance on `Z/NZ` (`N > 0`); mass conservation for the
unnormalized 1-step forward binomial heat operator `heatStep` (`p(x) + p(x - 1 mod N)`)
and its `t`-fold iterate `heatPow`; the exact discrete Dirichlet-energy dissipation
identities `4 * E2_Z N p - E2_Z N (heatStep N p) = dirichletEnergy N p` (and identically
for `heatDual`), yielding `t`-step `L^2` / Rényi-2 contraction
`E2_Z N (heatPow N t p) <= 4^t * E2_Z N p`; exact pointwise commutation of `heatStep` with
difference convolution `diffConvZ N (heatStep N p) (heatStep N q) z =
heatStep N (heatDual N (diffConvZ N p q)) z`, yielding the `16^t` smoothed Rényi-2
difference-energy contraction
`E2_Z N (diffConvZ N (heatPow N t p) (heatPow N t q)) <= 16^t * E2_Z N (diffConvZ N p q)`;
and the exact interval boundary identity `dirichletEnergy N (intervalInd L) = 2` and
`E2_Z N (heatStep N (intervalInd L)) = 4 * L - 2` for all `1 <= L < N`. Continuous-time
Gaussian heat flow, Shannon entropy, Marton / `Z`-PFR entropic distance minimization, and
`k`-AP density bounds are external to this file.
-/

namespace Erdos142.S2ZPFRSmoothedGaussian

/-! ### Part 1: Finite Sums, Modular Shift Invariance & Exact `Z/NZ` Heat-Flow Operators -/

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

theorem intFinSum_sub (f g : Nat → Int) :
    ∀ k, intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_sub f g k]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ k, intFinSum (fun i => c * f i) k = c * intFinSum f k
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f k]
    grind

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

private theorem intFinSum_indicator (g : Nat → Int) (x0 : Nat) :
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

private theorem intFinSum_const_one : ∀ k, intFinSum (fun _ => (1 : Int)) k = (k : Int)
  | 0 => rfl
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const_one k]
    omega

private theorem mod_add_left_mod (N a b : Nat) : (a % N + b) % N = (a + b) % N := by
  rw [Nat.add_mod (a % N) b N, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_cancel_right (N : Nat) (hN : 0 < N) (A B C : Nat)
    (heq : (A + C) % N = (B + C) % N) : A % N = B % N := by
  have hm : (A + C + (N - C % N)) % N = (B + C + (N - C % N)) % N := by
    rw [Nat.add_mod (A + C), heq, ← Nat.add_mod]
  have hc := Nat.mod_lt C hN
  have hdiv := Nat.div_add_mod C N
  have ea : A + C + (N - C % N) = A + (C / N + 1) * N := by grind
  have eb : B + C + (N - C % N) = B + (C / N + 1) * N := by grind
  rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm
  exact hm

theorem intFinSum_mod_add_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) (t : Nat) :
    intFinSum (fun x => f ((x + t) % N)) N = intFinSum f N := by
  let r := t % N
  have hr : r < N := Nat.mod_lt t hN
  have hrew : intFinSum (fun x => f ((x + t) % N)) N = intFinSum (fun x => f ((x + r) % N)) N := by
    apply intFinSum_congr N
    intro x _
    congr 1
    show (x + t) % N = (x + t % N) % N
    rw [Nat.add_mod x t N, Nat.add_mod x (t % N) N, Nat.mod_mod]
  rw [hrew]
  let a := N - r
  have hsplit : N = a + r := by omega
  have hsplit2 : N = r + a := by omega
  have hlhs := intFinSum_split (fun x => f ((x + r) % N)) a r
  rw [← hsplit] at hlhs
  have hrhs := intFinSum_split f r a
  rw [← hsplit2] at hrhs
  have h1 : intFinSum (fun x => f ((x + r) % N)) a = intFinSum (fun x => f (r + x)) a := by
    apply intFinSum_congr a
    intro x hx
    rw [Nat.mod_eq_of_lt (by omega : x + r < N), Nat.add_comm]
  have h2 : intFinSum (fun i => f ((a + i + r) % N)) r = intFinSum f r := by
    apply intFinSum_congr r
    intro i hi
    have he : a + i + r = i + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hi hr)]
  rw [hlhs, hrhs, h1, h2, Int.add_comm]

def zSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

/-- 1-step forward & dual discrete binomial heat-flow kernels on `Z/NZ` (unnormalized, weight 2). -/
def heatStep (N : Nat) (p : Nat → Int) (x : Nat) : Int := p x + p (zSub N x 1)

def heatDual (N : Nat) (p : Nat → Int) (x : Nat) : Int := p x + p ((x + 1) % N)

def heatPow (N : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, p => p
  | t + 1, p => heatStep N (heatPow N t p)

def E2_Z (N : Nat) (p : Nat → Int) : Int := intFinSum (fun x => p x * p x) N

def dirichletEnergy (N : Nat) (p : Nat → Int) : Int :=
  intFinSum (fun x => (p ((x + 1) % N) - p x) * (p ((x + 1) % N) - p x)) N

def diffConvZ (N : Nat) (p q : Nat → Int) (z : Nat) : Int :=
  intFinSum (fun y => p y * q (zSub N y z)) N

theorem zSub_add1_cancel (N : Nat) (hN : 0 < N) (x : Nat) (hx : x < N) :
    zSub N ((x + 1) % N) 1 = x := by
  unfold zSub
  by_cases hN1 : N = 1
  · subst hN1
    omega
  · have h1m : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m, Nat.add_mod ((x + 1) % N), Nat.mod_mod, ← Nat.add_mod]
    have he : x + 1 + (N - 1) = x + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem add1_zSub_cancel (N : Nat) (hN : 0 < N) (x : Nat) (hx : x < N) :
    (zSub N x 1 + 1) % N = x := by
  unfold zSub
  by_cases hN1 : N = 1
  · subst hN1
    omega
  · have h1m : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m, Nat.add_mod ((x + (N - 1)) % N), Nat.mod_mod, ← Nat.add_mod]
    have he : x + (N - 1) + 1 = x + N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem intFinSum_zSub1_eq (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    intFinSum (fun x => f (zSub N x 1)) N = intFinSum f N := by
  unfold zSub
  exact intFinSum_mod_add_eq N hN f (N - 1 % N)

/-! ### Part 2: Exact Mass Conservation & Discrete Dirichlet-Energy Dissipation Identity -/

theorem heatStep_sum_eq (N : Nat) (hN : 0 < N) (p : Nat → Int) :
    intFinSum (heatStep N p) N = 2 * intFinSum p N := by
  unfold heatStep
  rw [intFinSum_add, intFinSum_zSub1_eq N hN p]
  omega

theorem heatPow_sum_eq (N : Nat) (hN : 0 < N) (p : Nat → Int) :
    ∀ t, intFinSum (heatPow N t p) N = (2 ^ t : Int) * intFinSum p N
  | 0 => by simp [heatPow]
  | t + 1 => by
    rw [heatPow, heatStep_sum_eq N hN, heatPow_sum_eq N hN p t, Int.pow_succ]
    grind

/-- **MAIN OP-18 / S2 THEOREM 1A (EXACT DISCRETE DIRICHLET-ENERGY DISSIPATION IDENTITY)**:
    `4 * E2_Z N p - E2_Z N (heatStep N p) = dirichletEnergy N p` (and same for `heatDual`). -/
theorem heatStep_dirichlet_dissipation_identity (N : Nat) (hN : 0 < N) (p : Nat → Int) :
    4 * E2_Z N p - E2_Z N (heatStep N p) = dirichletEnergy N p := by
  have hdir_sh : dirichletEnergy N p =
      intFinSum (fun x => (p x - p (zSub N x 1)) * (p x - p (zSub N x 1))) N := by
    unfold dirichletEnergy
    rw [← intFinSum_mod_add_eq N hN (fun x => (p x - p (zSub N x 1)) * (p x - p (zSub N x 1))) 1]
    apply intFinSum_congr N
    intro x hx
    rw [zSub_add1_cancel N hN x hx]
  rw [hdir_sh]
  unfold E2_Z heatStep
  have hsum : intFinSum (fun x => (p x + p (zSub N x 1)) * (p x + p (zSub N x 1))) N +
              intFinSum (fun x => (p x - p (zSub N x 1)) * (p x - p (zSub N x 1))) N =
              4 * intFinSum (fun x => p x * p x) N := by
    rw [← intFinSum_add]
    have hpt : ∀ x, x < N →
        (p x + p (zSub N x 1)) * (p x + p (zSub N x 1)) +
        (p x - p (zSub N x 1)) * (p x - p (zSub N x 1)) =
        2 * (p x * p x) + 2 * (p (zSub N x 1) * p (zSub N x 1)) := fun _ _ => by grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left,
        intFinSum_zSub1_eq N hN (fun x => p x * p x)]
    omega
  omega

theorem heatDual_dirichlet_dissipation_identity (N : Nat) (hN : 0 < N) (p : Nat → Int) :
    4 * E2_Z N p - E2_Z N (heatDual N p) = dirichletEnergy N p := by
  unfold E2_Z heatDual dirichletEnergy
  have hsum : intFinSum (fun x => (p x + p ((x + 1) % N)) * (p x + p ((x + 1) % N))) N +
              intFinSum (fun x => (p ((x + 1) % N) - p x) * (p ((x + 1) % N) - p x)) N =
              4 * intFinSum (fun x => p x * p x) N := by
    rw [← intFinSum_add]
    have hpt : ∀ x, x < N →
        (p x + p ((x + 1) % N)) * (p x + p ((x + 1) % N)) +
        (p ((x + 1) % N) - p x) * (p ((x + 1) % N) - p x) =
        2 * (p x * p x) + 2 * (p ((x + 1) % N) * p ((x + 1) % N)) := fun _ _ => by grind
    rw [intFinSum_congr N hpt, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left,
        intFinSum_mod_add_eq N hN (fun x => p x * p x) 1]
    omega
  omega

theorem dirichletEnergy_nonneg (N : Nat) (p : Nat → Int) : 0 <= dirichletEnergy N p :=
  intFinSum_nonneg N (fun _ _ => int_sq_nonneg _)

/-- **MAIN OP-18 / S2 THEOREM 1B (EXACT `t`-STEP HEAT-FLOW `L^2` CONTRACTION / RÉNYI-2 ENTROPY GROWTH)**:
    `E2_Z N (heatPow N t p) <= 4^t * E2_Z N p` for EVERY `t : Nat`. -/
theorem heatPow_l2_contraction (N : Nat) (hN : 0 < N) (p : Nat → Int) :
    ∀ t, E2_Z N (heatPow N t p) <= (4 ^ t : Int) * E2_Z N p
  | 0 => by simp [heatPow]
  | t + 1 => by
    rw [heatPow]
    have hd := heatStep_dirichlet_dissipation_identity N hN (heatPow N t p)
    have hnn := dirichletEnergy_nonneg N (heatPow N t p)
    have h1 : E2_Z N (heatStep N (heatPow N t p)) <= 4 * E2_Z N (heatPow N t p) := by omega
    have ih := heatPow_l2_contraction N hN p t
    have hm := Int.mul_le_mul_of_nonneg_left ih (by omega : (0 : Int) <= 4)
    have hp : (4 : Int) * ((4 ^ t : Int) * E2_Z N p) = (4 ^ (t + 1) : Int) * E2_Z N p := by
      rw [Int.pow_succ]
      grind
    rw [hp] at hm
    exact Int.le_trans h1 hm

/-! ### Part 3: Exact Smoothed Difference-Convolution Commutation & `16^t` Ruzsa Contraction -/

/-- **MAIN OP-18 / S2 THEOREM 2A (EXACT SMOOTHED DIFFERENCE-CONVOLUTION COMMUTATION)**:
    `(heatStep p) ⊖ (heatStep q) = heatStep (heatDual (p ⊖ q))` pointwise on `Z/NZ`. -/
theorem heatStep_diffConv_comm (N : Nat) (hN : 0 < N) (p q : Nat → Int) (z : Nat) (hz : z < N) :
    diffConvZ N (heatStep N p) (heatStep N q) z = heatStep N (heatDual N (diffConvZ N p q)) z := by
  unfold diffConvZ heatStep heatDual
  have hexp : ∀ y, y < N →
      (p y + p (zSub N y 1)) * (q (zSub N y z) + q (zSub N (zSub N y z) 1)) =
      p y * q (zSub N y z) + p y * q (zSub N (zSub N y z) 1) +
      p (zSub N y 1) * q (zSub N y z) + p (zSub N y 1) * q (zSub N (zSub N y z) 1) :=
    fun _ _ => by grind
  rw [intFinSum_congr N hexp, intFinSum_add, intFinSum_add, intFinSum_add]
  have hzSub_1 : ∀ y, zSub N (zSub N y z) 1 = zSub N y ((z + 1) % N) := by
    intro y
    unfold zSub
    rw [mod_add_left_mod]
    apply mod_add_cancel_right N hN _ _ (z + 1)
    have h1 := Nat.mod_lt 1 hN
    have hz_lt := Nat.mod_lt z hN
    have hdz := Nat.div_add_mod z N
    have hd1 := Nat.div_add_mod 1 N
    have hdz1 := Nat.div_add_mod (z + 1) N
    have hz1_lt := Nat.mod_lt (z + 1) hN
    have ea : y + (N - z % N) + (N - 1 % N) + (z + 1) = y + (z / N + 1 / N + 2) * N := by grind
    have eb : y + (N - ((z + 1) % N) % N) + (z + 1) = y + ((z + 1) / N + 1) * N := by
      rw [Nat.mod_mod]
      grind
    rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have hzSub_shift1 : ∀ y, y < N → zSub N ((y + 1) % N) z = zSub N y (zSub N z 1) := by
    intro y _
    unfold zSub
    rw [mod_add_left_mod]
    apply mod_add_cancel_right N hN _ _ (z + (N - 1 % N))
    have h1 := Nat.mod_lt 1 hN
    have hz_lt := Nat.mod_lt z hN
    have hdz := Nat.div_add_mod z N
    have hd1 := Nat.div_add_mod 1 N
    have hds := Nat.div_add_mod (z + (N - 1 % N)) N
    have hs_lt := Nat.mod_lt (z + (N - 1 % N)) hN
    have ea : y + 1 + (N - z % N) + (z + (N - 1 % N)) = y + (z / N + 1 / N + 2) * N := by grind
    have eb : y + (N - ((z + (N - 1 % N)) % N) % N) + (z + (N - 1 % N)) =
              y + ((z + (N - 1 % N)) / N + 1) * N := by
      rw [Nat.mod_mod]
      grind
    rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have hzSub_diag : ∀ y, y < N → zSub N (zSub N ((y + 1) % N) z) 1 = zSub N y z := by
    intro y _
    unfold zSub
    apply mod_add_cancel_right N hN _ _ (z + 1)
    have hassoc1 : (((y + 1) % N + (N - z % N)) % N + (N - 1 % N)) + (z + 1) =
                   ((y + 1) % N + (N - z % N)) % N + ((N - 1 % N) + (z + 1)) := by omega
    rw [hassoc1, mod_add_left_mod]
    have hassoc2 : (y + 1) % N + (N - z % N) + ((N - 1 % N) + (z + 1)) =
                   (y + 1) % N + ((N - z % N) + (N - 1 % N) + (z + 1)) := by omega
    rw [hassoc2, mod_add_left_mod]
    have h1 := Nat.mod_lt 1 hN
    have hz_lt := Nat.mod_lt z hN
    have hdz := Nat.div_add_mod z N
    have hd1 := Nat.div_add_mod 1 N
    have e1 : (y + 1) + ((N - z % N) + (N - 1 % N) + (z + 1)) =
              (y + 1) + (z / N + 1 / N + 2) * N := by grind
    have e2 : y + (N - z % N) + (z + 1) = (y + 1) + (z / N + 1) * N := by grind
    rw [e1, e2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have hs2 : intFinSum (fun y => p y * q (zSub N (zSub N y z) 1)) N =
             intFinSum (fun y => p y * q (zSub N y ((z + 1) % N))) N :=
    intFinSum_congr N (fun y _ => by rw [hzSub_1])
  have hs3 : intFinSum (fun y => p (zSub N y 1) * q (zSub N y z)) N =
             intFinSum (fun y => p y * q (zSub N y (zSub N z 1))) N := by
    rw [← intFinSum_mod_add_eq N hN (fun y => p (zSub N y 1) * q (zSub N y z)) 1]
    apply intFinSum_congr N
    intro y hy
    rw [zSub_add1_cancel N hN y hy, hzSub_shift1 y hy]
  have hs4 : intFinSum (fun y => p (zSub N y 1) * q (zSub N (zSub N y z) 1)) N =
             intFinSum (fun y => p y * q (zSub N y z)) N := by
    rw [← intFinSum_mod_add_eq N hN (fun y => p (zSub N y 1) * q (zSub N (zSub N y z) 1)) 1]
    apply intFinSum_congr N
    intro y hy
    rw [zSub_add1_cancel N hN y hy, hzSub_diag y hy]
  rw [hs2, hs3, hs4, add1_zSub_cancel N hN z hz]
  dsimp only
  omega

/-- **MAIN OP-18 / S2 THEOREM 2B (EXACT `16^t` SMOOTHED RÉNYI-2 RUZSA ENERGY CONTRACTION OVER `Z/NZ`)**:
    For EVERY `N > 0`, EVERY `p, q : Z/NZ → Int`, and EVERY heat-flow time `t : Nat`:
      `E2_Z N (diffConvZ N (heatPow N t p) (heatPow N t q)) <= 16^t * E2_Z N (diffConvZ N p q)`. -/
theorem s2_smoothed_ruzsa_energy_contraction (N : Nat) (hN : 0 < N) (p q : Nat → Int) :
    ∀ t, E2_Z N (diffConvZ N (heatPow N t p) (heatPow N t q)) <= (16 ^ t : Int) * E2_Z N (diffConvZ N p q)
  | 0 => by simp [heatPow]
  | t + 1 => by
    rw [heatPow, heatPow]
    let pt := heatPow N t p
    let qt := heatPow N t q
    have hcomm : E2_Z N (diffConvZ N (heatStep N pt) (heatStep N qt)) =
                 E2_Z N (heatStep N (heatDual N (diffConvZ N pt qt))) := by
      unfold E2_Z
      apply intFinSum_congr N
      intro z hz
      rw [heatStep_diffConv_comm N hN pt qt z hz]
    rw [hcomm]
    have hd1 := heatStep_dirichlet_dissipation_identity N hN (heatDual N (diffConvZ N pt qt))
    have hnn1 := dirichletEnergy_nonneg N (heatDual N (diffConvZ N pt qt))
    have hd2 := heatDual_dirichlet_dissipation_identity N hN (diffConvZ N pt qt)
    have hnn2 := dirichletEnergy_nonneg N (diffConvZ N pt qt)
    have h16 : E2_Z N (heatStep N (heatDual N (diffConvZ N pt qt))) <=
               16 * E2_Z N (diffConvZ N pt qt) := by omega
    have ih := s2_smoothed_ruzsa_energy_contraction N hN p q t
    have hm := Int.mul_le_mul_of_nonneg_left ih (by omega : (0 : Int) <= 16)
    have hp : (16 : Int) * ((16 ^ t : Int) * E2_Z N (diffConvZ N p q)) =
              (16 ^ (t + 1) : Int) * E2_Z N (diffConvZ N p q) := by
      rw [Int.pow_succ]
      grind
    rw [hp] at hm
    exact Int.le_trans h16 hm

/-! ### Part 4: Exact Boundary-Stability of Intervals / Convex Progressions Under Heat Flow -/

def intervalInd (L x : Nat) : Int := if x < L then 1 else 0

/-- **MAIN OP-18 / S2 THEOREM 3 (EXACT INTERVAL BOUNDARY DIRICHLET ENERGY `= 2` & HEAT STABILITY)**:
    For EVERY interval `{0 .. L - 1}` (`1 <= L < N`) on `Z/NZ`:
      1. `dirichletEnergy N (intervalInd L) = 2` (only the 2 endpoints `L - 1` and `N - 1` contribute),
      2. `E2_Z N (heatStep N (intervalInd L)) = 4 * L - 2` (exact boundary leakage `2 / (4*L) → 0`). -/
theorem s2_interval_boundary_dirichlet_eq_2 (N L : Nat) (hL1 : 1 <= L) (hLN : L < N) :
    dirichletEnergy N (intervalInd L) = 2 ∧ E2_Z N (heatStep N (intervalInd L)) = 4 * (L : Int) - 2 := by
  have hdir : dirichletEnergy N (intervalInd L) = 2 := by
    unfold dirichletEnergy intervalInd
    have hpt : ∀ x, x < N →
        ((if (x + 1) % N < L then (1 : Int) else 0) - (if x < L then 1 else 0)) *
        ((if (x + 1) % N < L then (1 : Int) else 0) - (if x < L then 1 else 0)) =
        (if x = L - 1 then (1 : Int) else 0) + (if x = N - 1 then (1 : Int) else 0) := by
      intro x hx
      by_cases h1 : x = L - 1
      · subst h1
        have hlt : L - 1 < L := by omega
        have hmod : (L - 1 + 1) % N = L := by
          rw [Nat.sub_add_cancel hL1, Nat.mod_eq_of_lt hLN]
        have hne : L - 1 ≠ N - 1 := by omega
        simp [hlt, hmod, hne]
      · by_cases h2 : x = N - 1
        · subst h2
          have hnot : ¬(N - 1 < L) := by omega
          have hmod : (N - 1 + 1) % N = 0 := by
            rw [Nat.sub_add_cancel (by omega : 1 <= N), Nat.mod_self]
          have hpos : 0 < L := by omega
          simp [h1, hnot, hmod, hpos]
        · have hmod : (x + 1) % N = x + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          simp only [h1, h2, ite_false, Int.add_zero]
          by_cases hlt : x < L
          · have hlt2 : x + 1 < L := by omega
            simp [hlt, hlt2]
          · have hnot2 : ¬(x + 1 < L) := by omega
            simp [hlt, hnot2]
    rw [intFinSum_congr N hpt, intFinSum_add]
    rw [intFinSum_indicator (fun _ => (1 : Int)) (L - 1) N (by omega),
        intFinSum_indicator (fun _ => (1 : Int)) (N - 1) N (by omega)]
    rfl
  refine ⟨hdir, ?_⟩
  have hdiss := heatStep_dirichlet_dissipation_identity N (by omega) (intervalInd L)
  have hE2 : E2_Z N (intervalInd L) = (L : Int) := by
    unfold E2_Z intervalInd
    have hsp : N = L + (N - L) := by omega
    have hsplit := intFinSum_split
      (fun x => (if x < L then (1 : Int) else 0) * (if x < L then 1 else 0)) L (N - L)
    rw [← hsp] at hsplit
    have hA : intFinSum (fun x => (if x < L then (1 : Int) else 0) * (if x < L then 1 else 0)) L = (L : Int) := by
      calc intFinSum (fun x => (if x < L then (1 : Int) else 0) * (if x < L then 1 else 0)) L
          = intFinSum (fun _ => (1 : Int)) L := intFinSum_congr L (fun x hx => by simp [hx])
        _ = (L : Int) := intFinSum_const_one L
    have hB : intFinSum (fun i => (if L + i < L then (1 : Int) else 0) * (if L + i < L then 1 else 0)) (N - L) = 0 := by
      calc intFinSum (fun i => (if L + i < L then (1 : Int) else 0) * (if L + i < L then 1 else 0)) (N - L)
          = intFinSum (fun _ => (0 : Int)) (N - L) := intFinSum_congr (N - L) (fun i _ => by
              have hnot : ¬(L + i < L) := by omega
              simp [hnot])
        _ = 0 := intFinSum_zero (N - L)
    rw [hsplit, hA, hB, Int.add_zero]
  rw [hE2, hdir] at hdiss
  omega

end Erdos142.S2ZPFRSmoothedGaussian
