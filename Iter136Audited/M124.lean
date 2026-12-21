set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M124 — 2D Annihilator Subgroups on `F_5^n × F_5^n` and Rational-Free Chang Polylog Codimension Cap

- **Original atlas filename:** `M03_2D_Sanders_PolylogSubspaceCore.lean`
- **Namespace:** `Erdos142.M03_2D_SandersPolylog`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to six proof-script compatibility errors:
1. A redundant `; simp` after `rw [hz]` (which already closed `0 + 5 * 0 = 0` by `rfl`)
   in `f5Dot_neg_right`.
2. Calling `omega` directly on unfactored nonlinear products `c * f5Dot n a x` and
   `c * f5Dot n b y` in `m03_2d_annihilator_span_invariance`.
3. `simp` making no progress on `^ 1` and unparameterized `rw [Int.pow_succ, Int.pow_succ]`
   rewriting the left-hand side twice in `int_pow_strict_mono_nonneg`.
4. Chaining `; omega` on the same line as `have h2 := by simp [...]` in `int_sq_nonneg`.
5. Asking `omega` to discharge `0 ≤ ((2 ^ p : Nat) : Int)` and passing explicit arguments
   to implicit-argument `Int.mul_pow` in `m03_chang_polylog_codim_explicit_linear_cap`.

No mathematical defects were found in any of the 13 original theorem statements. All 13
original theorems are proved verbatim without weakening in standalone zero-import
Lean 4.36.0 Core, accompanied by six supplementary theorems verifying base-5 range
closure (`f5Add_lt`, `f5Neg_lt`), strictness of the odd double-factorial envelope
(`oddDF_strict_lt_two_p_pow_p`), and concrete plus all-`p` non-vacuity witnesses for
both the 2D annihilator subgroup theorems and the conditional Chang polylog codimension
cap (`nonvacuity_m03_2d_annihilator_span_and_subgroup`,
`nonvacuity_m03_chang_polylog_codim_concrete`, `nonvacuity_m03_chang_polylog_codim_all_p`).

**Exact formal boundary:** This module machine-checks (1) `F_5^n` digitwise addition,
negation, dot product, and scalar multiplication, together with exact linear-span
annihilator invariance (`m03_2d_annihilator_span_invariance`) and constructive 2D
subgroup certification (`m03_2d_annihilator_is_subgroup2D`) for `annList2D n B`;
(2) the exact odd double-factorial envelope `oddDF p ≤ (2 * p) ^ p` (and strict `<`)
for all `p ≥ 1`; and (3) the rational-free integer extraction
`(d : Int) * (η_num * η_num) ≤ 16 * (p : Int) * (B * B)` conditional on explicit
correlation (`d * η_num * MA ≤ Δ`), inverse-density (`C * 5^d ≤ K * MA`, `K ≤ 2^p`),
and Chang `2p`-th moment (`hchang`) hypotheses, with joint satisfiability proved for
both a concrete nontrivial instance (`d = 2, p = 2, η_num = 2`) and all `p ≥ 1`.
It does not prove Chang's dissociated-character moment inequality `hchang` inside this
standalone file, does not construct dissociated spectra or Sanders/Bogolyubov-Ruzsa
subspaces for 4-AP-free sets, and does not prove asymptotic bounds for Erdős #142.
-/

namespace Erdos142.M03_2D_SandersPolylog

/-! ### Part 1: `F_5^n` Group/Dot/Scalar Arithmetic & Exact Linear-Span Annihilators -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

def f5Scale (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, x => f5Add n (f5Scale n c x) x

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hr : (x % 5 + y % 5) % 5 < 5 := Nat.mod_lt _ (by omega)
    rw [Nat.pow_succ]
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    unfold f5Neg
    have ih := f5Neg_lt n (x / 5)
    have hr : (5 - x % 5) % 5 < 5 := Nat.mod_lt _ (by omega)
    rw [Nat.pow_succ]
    omega

theorem f5Dot_zero_left : ∀ m y, f5Dot m 0 y = 0
  | 0, _ => rfl
  | q + 1, y => by
    unfold f5Dot
    simp [f5Dot_zero_left q]

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Dot
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_zero_right (m x : Nat) : f5Dot m x 0 = 0 := by
  rw [f5Dot_comm, f5Dot_zero_left]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    unfold f5Dot f5Add
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_add_right n (g / 5) (x / 5) (y / 5)]
    rw [Nat.add_mod, Nat.mul_mod (g % 5), Nat.mod_mod (x % 5 + y % 5), ← Nat.mul_mod,
        Nat.mod_mod (f5Dot n _ _ + _), ← Nat.add_mod]
    rw [Nat.add_mod ((g % 5 * (x % 5) + _) % 5), Nat.mod_mod,
        Nat.mod_mod (g % 5 * (y % 5) + _), ← Nat.add_mod]
    congr 1
    grind

theorem f5Dot_add_left (n g1 g2 x : Nat) :
    f5Dot n (f5Add n g1 g2) x = (f5Dot n g1 x + f5Dot n g2 x) % 5 := by
  rw [f5Dot_comm, f5Dot_add_right, f5Dot_comm n x g1, f5Dot_comm n x g2]

theorem f5Dot_scale_left (n : Nat) : ∀ c a x, f5Dot n (f5Scale n c a) x = (c * f5Dot n a x) % 5
  | 0, _, _ => by simp [f5Scale, f5Dot_zero_left]
  | c + 1, a, x => by
    unfold f5Scale
    rw [f5Dot_add_left, f5Dot_scale_left n c a x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    grind

theorem f5Dot_neg_right (n a x : Nat) : (f5Dot n a (f5Neg n x) + f5Dot n a x) % 5 = 0 := by
  rw [← f5Dot_add_right]
  have h0 : ∀ m u, f5Add m (f5Neg m u) u = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih =>
      intro u
      unfold f5Add f5Neg
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, ih]
      have hz : ((5 - u % 5) % 5 + u % 5) % 5 = 0 := by omega
      rw [hz]
  rw [h0, f5Dot_zero_right]

def linComb2D (n : Nat) : List (Nat × Nat) → List Nat → Nat × Nat
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | (a, b) :: bs, c :: cs =>
    let rest := linComb2D n bs cs
    (f5Add n (f5Scale n c a) rest.1, f5Add n (f5Scale n c b) rest.2)

def annList2D (n : Nat) (B : List (Nat × Nat)) (x y : Nat) : Bool :=
  B.all (fun p => decide ((f5Dot n p.1 x + f5Dot n p.2 y) % 5 = 0))

/-- **MAIN THEOREM 1 (EXACT BASIS-SPANNING ANNIHILATOR INVARIANCE ON `F_5^n × F_5^n`)**:
    If `annList2D n B x y = true`, then for EVERY coefficient list `cs : List Nat`,
    `(x, y)` annihilates the `F_5`-linear combination `linComb2D n B cs`. -/
theorem m03_2d_annihilator_span_invariance (n : Nat) (x y : Nat) :
    ∀ (B : List (Nat × Nat)) (cs : List Nat),
      annList2D n B x y = true →
      (f5Dot n (linComb2D n B cs).1 x + f5Dot n (linComb2D n B cs).2 y) % 5 = 0
  | [], _, _ => by simp [linComb2D, f5Dot_zero_left]
  | _ :: _, [], _ => by simp [linComb2D, f5Dot_zero_left]
  | (a, b) :: bs, c :: cs, hann => by
    unfold annList2D at hann
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hann
    have ih := m03_2d_annihilator_span_invariance n x y bs cs hann.2
    unfold linComb2D
    rw [f5Dot_add_left, f5Dot_add_left, f5Dot_scale_left, f5Dot_scale_left]
    have h1 : (f5Dot n a x + f5Dot n b y) % 5 = 0 := hann.1
    have hmul : (c * f5Dot n a x + c * f5Dot n b y) % 5 = 0 := by
      rw [← Nat.mul_add, Nat.mul_mod, h1]
      simp
    have hmod :
        ((c * f5Dot n a x % 5 + f5Dot n (linComb2D n bs cs).1 x) % 5 +
         (c * f5Dot n b y % 5 + f5Dot n (linComb2D n bs cs).2 y) % 5) % 5 =
        ((c * f5Dot n a x + c * f5Dot n b y) +
         (f5Dot n (linComb2D n bs cs).1 x + f5Dot n (linComb2D n bs cs).2 y)) % 5 := by
      omega
    rw [hmod]
    omega

structure IsSubgroup2D (n : Nat) (H : Nat → Nat → Bool) : Prop where
  zero_mem : H 0 0 = true
  add_mem  : ∀ h1 g1 h2 g2, h1 < 5 ^ n → g1 < 5 ^ n → h2 < 5 ^ n → g2 < 5 ^ n →
               H h1 g1 = true → H h2 g2 = true → H (f5Add n h1 h2) (f5Add n g1 g2) = true
  neg_mem  : ∀ h g, h < 5 ^ n → g < 5 ^ n → H h g = true → H (f5Neg n h) (f5Neg n g) = true

/-- **MAIN THEOREM 2 (CONSTRUCTIVE 2D SUBGROUP CERTIFICATION FOR `annList2D n B`)**:
    For EVERY finite generating list `B : List (Nat × Nat)`, `annList2D n B` is a bona fide `IsSubgroup2D n`. -/
theorem m03_2d_annihilator_is_subgroup2D (n : Nat) (B : List (Nat × Nat)) :
    IsSubgroup2D n (annList2D n B) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold annList2D
    rw [List.all_eq_true]
    intro p _
    simp [f5Dot_zero_right]
  · intro h1 g1 h2 g2 _ _ _ _ hH1 hH2
    unfold annList2D at hH1 hH2 ⊢
    rw [List.all_eq_true] at hH1 hH2 ⊢
    intro p hp
    have e1 := of_decide_eq_true (hH1 p hp)
    have e2 := of_decide_eq_true (hH2 p hp)
    rw [decide_eq_true_eq, f5Dot_add_right, f5Dot_add_right]
    omega
  · intro h g _ _ hH
    unfold annList2D at hH ⊢
    rw [List.all_eq_true] at hH ⊢
    intro p hp
    have e1 := of_decide_eq_true (hH p hp)
    have hn1 := f5Dot_neg_right n p.1 h
    have hn2 := f5Dot_neg_right n p.2 g
    rw [decide_eq_true_eq]
    omega

/-! ### Part 2: THEOREMS 3 & 4 — FACTORIAL ENVELOPE & RATIONAL-FREE CHANG POLYLOG CODIM CAP -/

def oddDF : Nat → Nat
  | 0 => 1
  | p + 1 => (2 * p + 1) * oddDF p

/-- **MAIN THEOREM 3 (EXACT FACTORIAL ENVELOPE `oddDF p <= (2 * p)^p` FOR ALL `p >= 1`)** -/
theorem oddDF_le_two_p_pow_p : ∀ p : Nat, 1 <= p → oddDF p <= (2 * p) ^ p
  | 0, h => by omega
  | 1, _ => by decide
  | p + 2, _ => by
    have ih := oddDF_le_two_p_pow_p (p + 1) (by omega)
    have hbase : 2 * (p + 1) <= 2 * (p + 2) := by omega
    have hpow_mono : ∀ a b k : Nat, a <= b → a ^ k <= b ^ k := by
      intro a b k hab
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ihr hab
    have h1 := Nat.le_trans ih (hpow_mono (2 * (p + 1)) (2 * (p + 2)) (p + 1) hbase)
    unfold oddDF
    rw [Nat.pow_succ (2 * (p + 2)) (p + 1)]
    have h2 : 2 * (p + 1) + 1 <= 2 * (p + 2) := by omega
    have hm := Nat.mul_le_mul h2 h1
    rw [Nat.mul_comm (2 * (p + 2))] at hm
    exact hm

/-- Supplementary strictness: `oddDF p < (2 * p) ^ p` holds strictly for all `p >= 1`. -/
theorem oddDF_strict_lt_two_p_pow_p : ∀ p : Nat, 1 <= p → oddDF p < (2 * p) ^ p
  | 0, h => by omega
  | 1, _ => by decide
  | p + 2, _ => by
    have hle := oddDF_le_two_p_pow_p (p + 1) (by omega)
    have hbase : 2 * (p + 1) <= 2 * (p + 2) := by omega
    have hpow_mono : ∀ a b k : Nat, a <= b → a ^ k <= b ^ k := by
      intro a b k hab
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ihr hab
    have h1 : oddDF (p + 1) <= (2 * (p + 2)) ^ (p + 1) :=
      Nat.le_trans hle (hpow_mono (2 * (p + 1)) (2 * (p + 2)) (p + 1) hbase)
    have hpos : 0 < oddDF (p + 1) := by
      have hodd_pos : ∀ k, 0 < oddDF k := by
        intro k
        induction k with
        | zero => decide
        | succ r ihr =>
          unfold oddDF
          exact Nat.mul_pos (by omega) ihr
      exact hodd_pos (p + 1)
    unfold oddDF
    rw [Nat.pow_succ (2 * (p + 2)) (p + 1)]
    have hlt1 : (2 * (p + 1) + 1) * oddDF (p + 1) < (2 * (p + 2)) * oddDF (p + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have hle2 : (2 * (p + 2)) * oddDF (p + 1) <= (2 * (p + 2)) * (2 * (p + 2)) ^ (p + 1) :=
      Nat.mul_le_mul_left (2 * (p + 2)) h1
    rw [Nat.mul_comm (2 * (p + 2)) ((2 * (p + 2)) ^ (p + 1))] at hle2
    exact Nat.lt_of_lt_of_le hlt1 hle2

theorem int_pow_strict_mono_nonneg {a b : Int} (ha : 0 <= a) (hab : a < b) :
    ∀ p : Nat, 1 <= p → a ^ p < b ^ p
  | 0, hp => by omega
  | 1, _ => by
    rw [Int.pow_one, Int.pow_one]
    exact hab
  | p + 2, _ => by
    have ih := int_pow_strict_mono_nonneg ha hab (p + 1) (by omega)
    rw [Int.pow_succ a (p + 1), Int.pow_succ b (p + 1)]
    have hb_pos : 0 < b := by omega
    have h1 : a ^ (p + 1) * a <= a ^ (p + 1) * b :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) (Int.pow_nonneg ha)
    have h2 : a ^ (p + 1) * b < b ^ (p + 1) * b :=
      Int.mul_lt_mul_of_pos_right ih hb_pos
    exact Int.lt_of_le_of_lt h1 h2

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-- **MAIN THEOREM 4 (EXACT RATIONAL-FREE CHANG POLYLOG CODIMENSION CAP: `d * η^2 <= 16 * p * B^2`)**:
    Conditional algebraic implication consuming a Chang `2*p`-th moment bound
    `Δ^(2*p) <= C * MA^(2*p - 1) * 5^d * oddDF p * (4 * d * B^2)^p`.
    If `p >= 1`, `d >= 1`, `MA > 0`, `B >= 0`, `η_num >= 0`:
      * `d * η_num * MA <= Δ` (large correlation on all `d` dissociated characters),
      * `C * 5^d <= K * MA` (`K` is the inverse density `1 / α`), and
      * `K <= 2 ^ p` (choose `p := ⌈log_2(1/α)⌉`),
    then unconditionally over `Int` (zero reals, zero logarithms, zero roots):
      `(d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B)`. -/
theorem m03_chang_polylog_codim_explicit_linear_cap
    (d p : Nat) (hd : 1 <= d) (hp : 1 <= p)
    (C MA K B η_num Δ : Int)
    (hMA_pos : 0 < MA) (hB_nn : 0 <= B) (hη_nn : 0 <= η_num)
    (hΔ_lb : (d : Int) * η_num * MA <= Δ)
    (hdens : C * ((5 ^ d : Nat) : Int) <= K * MA)
    (hK_pow : K <= ((2 ^ p : Nat) : Int))
    (hchang : Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) :
    (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) := by
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hBsq_nn : 0 <= B * B := Int.mul_nonneg hB_nn hB_nn
  have hLHS_nn : 0 <= (d : Int) * η_num * MA :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd_pos) hη_nn) (Int.le_of_lt hMA_pos)
  have hpow_mono : ∀ a b : Int, 0 <= a → a <= b → ∀ m : Nat, a ^ m <= b ^ m := by
    intro a b ha hab m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Int.pow_succ a r, Int.pow_succ b r]
      exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (Int.le_trans ha hab))
  have h1 := Int.le_trans (hpow_mono _ _ hLHS_nn hΔ_lb (2 * p)) hchang
  -- Substitute `C * 5^d <= K * MA <= 2^p * MA` and `oddDF p <= (2*p)^p`
  have hK_le : C * ((5 ^ d : Nat) : Int) <= ((2 ^ p : Nat) : Int) * MA :=
    Int.le_trans hdens (Int.mul_le_mul_of_nonneg_right hK_pow (Int.le_of_lt hMA_pos))
  have hod_le : ((oddDF p : Nat) : Int) <= (2 * (p : Int)) ^ p := by
    have h := Int.ofNat_le.mpr (oddDF_le_two_p_pow_p p hp)
    rw [Int.natCast_pow, Int.natCast_mul] at h
    exact h
  have hrest_nn : 0 <= MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.pow_nonneg (Int.le_of_lt hMA_pos)) (Int.natCast_nonneg (oddDF p)))
      (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) hBsq_nn))
  have h2 : C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) <=
            ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
    have hre1 : C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) =
                (C * ((5 ^ d : Nat) : Int)) * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) := by
      grind
    rw [hre1]
    have ha := Int.mul_le_mul_of_nonneg_right hK_le hrest_nn
    have hMA_exp : MA * MA ^ (2 * p - 1) = MA ^ (2 * p) := by
      have e : 2 * p = (2 * p - 1) + 1 := by omega
      rw [e, Int.pow_succ]
      grind
    have hb : ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) <=
              ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) := by
      have hre2 : ((2 ^ p : Nat) : Int) * MA * (MA ^ (2 * p - 1) * ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p)) =
                  (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((oddDF p : Nat) : Int) := by
        rw [← hMA_exp]
        grind
      have hre3 : ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
                  (((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p)) * ((2 * (p : Int)) ^ p) := by
        grind
      rw [hre2, hre3]
      have hfac_nn : 0 <= ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * ((4 * (d : Int) * (B * B)) ^ p) :=
        Int.mul_nonneg
          (Int.mul_nonneg (Int.natCast_nonneg (2 ^ p)) (Int.pow_nonneg (Int.le_of_lt hMA_pos)))
          (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hd_pos)) hBsq_nn))
      exact Int.mul_le_mul_of_nonneg_left hod_le hfac_nn
    exact Int.le_trans ha hb
  have h3 := Int.le_trans h1 h2
  -- Rewrite both sides as `(MA^(2*p) * d^p) * (...)^p` and cancel `MA^(2*p) * d^p > 0`
  have hL_rew : ((d : Int) * η_num * MA) ^ (2 * p) =
      (MA ^ (2 * p) * (d : Int) ^ p) * ((d : Int) * (η_num * η_num)) ^ p := by
    have hsq : ((d : Int) * η_num * MA) ^ (2 * p) =
        (((d : Int) * η_num * MA) * ((d : Int) * η_num * MA)) ^ p := by
      rw [Int.pow_mul]
      simp [Int.pow_succ]
    have hma2 : MA ^ (2 * p) = (MA * MA) ^ p := by
      rw [Int.pow_mul]
      simp [Int.pow_succ]
    rw [hsq, hma2, ← Int.mul_pow, ← Int.mul_pow]
    congr 1
    grind
  have hR_rew : ((2 ^ p : Nat) : Int) * MA ^ (2 * p) * (((2 * (p : Int)) ^ p) * ((4 * (d : Int) * (B * B)) ^ p)) =
                (MA ^ (2 * p) * (d : Int) ^ p) * (16 * (p : Int) * (B * B)) ^ p := by
    have h2p : ((2 ^ p : Nat) : Int) = (2 : Int) ^ p := by
      rw [Int.natCast_pow]
      rfl
    rw [h2p]
    have hprod1 : (2 : Int) ^ p * ((2 * (p : Int)) ^ p * (4 * (d : Int) * (B * B)) ^ p) =
                  (d : Int) ^ p * (16 * (p : Int) * (B * B)) ^ p := by
      rw [← Int.mul_pow, ← Int.mul_pow, ← Int.mul_pow]
      congr 1
      grind
    rw [Int.mul_comm ((2 : Int) ^ p) (MA ^ (2 * p)), Int.mul_assoc, hprod1, ← Int.mul_assoc]
  rw [hL_rew, hR_rew] at h3
  have hpos_fac : 0 < MA ^ (2 * p) * (d : Int) ^ p :=
    Int.mul_pos (Int.pow_pos hMA_pos) (Int.pow_pos hd_pos)
  have hpow_le : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p := by
    by_cases hle : ((d : Int) * (η_num * η_num)) ^ p <= (16 * (p : Int) * (B * B)) ^ p
    · exact hle
    · exfalso
      have hmul_lt :=
        Int.mul_lt_mul_of_pos_left
          (by omega : (16 * (p : Int) * (B * B)) ^ p < ((d : Int) * (η_num * η_num)) ^ p)
          hpos_fac
      omega
  -- Extract `p`-th root strictly over `Int`
  by_cases hfin : (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B)
  · exact hfin
  · exfalso
    have hR_nn : 0 <= 16 * (p : Int) * (B * B) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hp_pos)) hBsq_nn
    have hlt :=
      int_pow_strict_mono_nonneg hR_nn
        (by omega : 16 * (p : Int) * (B * B) < (d : Int) * (η_num * η_num)) p hp
    omega

/-! ### Part 3: Concrete and Parameterized Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `m03_2d_annihilator_span_invariance` and
    `m03_2d_annihilator_is_subgroup2D` on `F_5^2 × F_5^2` with a nonzero annihilator
    `(x, y) = (2, 4)` of `B = [(1, 2)]` and nontrivial coefficient list `cs = [3]`. -/
theorem nonvacuity_m03_2d_annihilator_span_and_subgroup :
    ∃ (n x y : Nat) (B : List (Nat × Nat)) (cs : List Nat),
      0 < x ∧ 0 < y ∧ x < 5 ^ n ∧ y < 5 ^ n ∧
      annList2D n B x y = true ∧
      IsSubgroup2D n (annList2D n B) ∧
      (f5Dot n (linComb2D n B cs).1 x + f5Dot n (linComb2D n B cs).2 y) % 5 = 0 := by
  refine ⟨2, 2, 4, [(1, 2)], [3], by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · exact m03_2d_annihilator_is_subgroup2D 2 [(1, 2)]
  · exact m03_2d_annihilator_span_invariance 2 2 4 [(1, 2)] [3] (by decide)

/-- Concrete nontrivial non-vacuity witness for `m03_chang_polylog_codim_explicit_linear_cap`
    with `d = 2, p = 2, C = 1, MA = 10, K = 4, B = 1, η_num = 2, Δ = 40` (all strictly positive). -/
theorem nonvacuity_m03_chang_polylog_codim_concrete :
    ∃ (d p : Nat) (C MA K B η_num Δ : Int),
      1 <= d ∧ 1 <= p ∧ 0 < MA ∧ 0 < B ∧ 0 < η_num ∧
      (d : Int) * η_num * MA <= Δ ∧
      C * ((5 ^ d : Nat) : Int) <= K * MA ∧
      K <= ((2 ^ p : Nat) : Int) ∧
      Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) *
        ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) ∧
      (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) := by
  refine ⟨2, 2, 1, 10, 4, 1, 2, 40,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  exact m03_chang_polylog_codim_explicit_linear_cap 2 2 (by decide) (by decide)
    1 10 4 1 2 40 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Parameterized all-`p` (`p >= 1`) non-vacuity family for
    `m03_chang_polylog_codim_explicit_linear_cap`, showing the Chang moment, density,
    and correlation hypotheses are jointly satisfiable at every moment order `p >= 1`. -/
theorem nonvacuity_m03_chang_polylog_codim_all_p (p : Nat) (hp : 1 <= p) :
    ∃ (d : Nat) (C MA K B η_num Δ : Int),
      1 <= d ∧ 0 < MA ∧ 0 < B ∧ 0 < η_num ∧
      (d : Int) * η_num * MA <= Δ ∧
      C * ((5 ^ d : Nat) : Int) <= K * MA ∧
      K <= ((2 ^ p : Nat) : Int) ∧
      Δ ^ (2 * p) <= C * MA ^ (2 * p - 1) * ((5 ^ d : Nat) : Int) *
        ((oddDF p : Nat) : Int) * ((4 * (d : Int) * (B * B)) ^ p) ∧
      (d : Int) * (η_num * η_num) <= 16 * (p : Int) * (B * B) := by
  have h2p_ge1 : (1 : Int) <= ((2 ^ p : Nat) : Int) := by
    have hnat : 1 <= 2 ^ p := Nat.one_le_pow p 2 (by omega)
    exact Int.ofNat_le.mpr hnat
  have hdens : (1 : Int) * ((5 ^ 1 : Nat) : Int) <= ((2 ^ p : Nat) : Int) * 5 := by
    have hm := Int.mul_le_mul_of_nonneg_right h2p_ge1 (by omega : (0 : Int) <= 5)
    simpa using hm
  have hodd_ge1 : (1 : Int) <= ((oddDF p : Nat) : Int) := by
    have hnat : ∀ k, 1 <= oddDF k := by
      intro k
      induction k with
      | zero => decide
      | succ r ihr =>
        unfold oddDF
        have hmul := Nat.mul_le_mul (by omega : 1 <= 2 * r + 1) ihr
        simpa using hmul
    exact Int.ofNat_le.mpr (hnat p)
  have h4p_ge1 : (1 : Int) <= (4 : Int) ^ p := by
    have hnat : 1 <= 4 ^ p := Nat.one_le_pow p 4 (by omega)
    have hcast := Int.ofNat_le.mpr hnat
    rw [Int.natCast_pow] at hcast
    exact hcast
  have hchang :
      (5 : Int) ^ (2 * p) <=
        1 * (5 : Int) ^ (2 * p - 1) * ((5 ^ 1 : Nat) : Int) *
          ((oddDF p : Nat) : Int) * ((4 * ((1 : Nat) : Int) * (1 * 1)) ^ p) := by
    have hpow5 : (5 : Int) ^ (2 * p - 1) * 5 = (5 : Int) ^ (2 * p) := by
      rw [← Int.pow_succ]
      congr 1
      omega
    have h5_nn : (0 : Int) <= (5 : Int) ^ (2 * p) := Int.pow_nonneg (by omega)
    have hfac_ge1 : (1 : Int) <= ((oddDF p : Nat) : Int) * (4 : Int) ^ p := by
      have hm := Int.mul_le_mul hodd_ge1 h4p_ge1 (by omega) (by omega)
      simpa using hm
    have hmul := Int.mul_le_mul_of_nonneg_left hfac_ge1 h5_nn
    have hrhs :
        1 * (5 : Int) ^ (2 * p - 1) * ((5 ^ 1 : Nat) : Int) *
          ((oddDF p : Nat) : Int) * ((4 * ((1 : Nat) : Int) * (1 * 1)) ^ p) =
        (5 : Int) ^ (2 * p) * (((oddDF p : Nat) : Int) * (4 : Int) ^ p) := by
      have h51 : ((5 ^ 1 : Nat) : Int) = 5 := by decide
      have h41 : (4 * ((1 : Nat) : Int) * (1 * 1)) = 4 := by decide
      rw [h51, h41, Int.one_mul, hpow5, Int.mul_assoc]
    rw [hrhs]
    simpa using hmul
  refine ⟨1, 1, 5, ((2 ^ p : Nat) : Int), 1, 1, 5,
    by decide, by decide, by decide, by decide,
    by decide, hdens, Int.le_refl _, hchang, ?_⟩
  exact m03_chang_polylog_codim_explicit_linear_cap 1 p (by decide) hp
    1 5 ((2 ^ p : Nat) : Int) 1 1 5 (by decide) (by decide) (by decide)
    (by decide) hdens (Int.le_refl _) hchang

end Erdos142.M03_2D_SandersPolylog
