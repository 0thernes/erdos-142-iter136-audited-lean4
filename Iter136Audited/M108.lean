set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M108 — Fiberwise-to-Quadratic Convolution Identity, Young `L^2` Lift, and Linear-Drift Absorption on `F_5^n`

- **Original atlas filename:** `M03_FiberwiseLinear_To_CollectiveQuadLiftCore.lean`
- **Namespace:** `Erdos142.M03FiberwiseCollectiveQuadLift`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to tactic/elaboration errors (`intFinSum_swap` zero-case rewrite,
semicolon scoping inside `by omega` / `by simp` / single-line `by_cases` bullets in
`intFinSum_indicator`, `intFinSum_base5_split`, `int_sq_nonneg`,
`m03_fiberwise_young_L2_to_quad_energy`, and
`m03_oneshot_fiberwise_to_multiplicative_quad_atom_jump`, un-unfolded `f5Add 0` in
`f5Add_zero_right`, over-eager `unfold f5Add` in `f5Add_assoc` and
`intFinSum_f5_translate`, dependent `Decidable` `rw` inside `if` in
`m03_fiberwise_to_quadratic_convolution_identity`, opaque `let`-bindings `D`/`M` inside
`omega` in `m03_oneshot_fiberwise_to_multiplicative_quad_atom_jump`, and un-unfolded
`Q'` in `m03_linear_offset_absorption_invariance`). No mathematical defects were found in
any of the 30 original theorem statements. All 30 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core, accompanied by 5
supplementary theorems: end-to-end linear-drift `L^2` absorption
(`m03_linear_drift_zero_offset_L2_identity`), universal sharpness of the Young `L^2`
inequality (`m03_fiberwise_young_L2_sharp`), non-vacuity of both branches of the one-shot
atom jump with strictly positive increment `p > 0, q > 0`
(`nonvacuity_m03_oneshot_branchA`, `nonvacuity_m03_oneshot_branchB`), and non-vacuity of
linear-drift absorption for a nontrivial quadratic map `Q(x) = x^2 mod 5` and nonzero
linear drift `L(x) = 2x mod 5` (`nonvacuity_m03_linear_offset_absorption`).

**Exact formal boundary:** This module machine-checks finite-group arithmetic on `F_5^n`
encoded in base 5, weighted integer Cauchy-Schwarz, the exact discrete convolution identity
`∑_h fiberSliceSum h c = ∑_t quadAtomSum t * quadAtomSum (t + c)` for any map
`Q : F_5^n → F_5^{d2}` and any `f : F_5^n → Int`, its `c = 0` `L^2` specialization, the
offset-agnostic Young `L^2` inequality `∑_c (∑_h S(h, c))^2 <= M^2 * ∑_t a(t)^2` for
`f >= 0`, the conditional one-shot multiplicative atom-mass jump from either branch, and
exact zero-codimension linear-drift absorption `Q'(x) = Q(x) - L(x)` for any additive map
`L : F_5^n → F_5^{d2}`. Notably, Theorems 1-4 hold for arbitrary maps `Q` (not restricted
to degree-2 polynomials). This module does not formalize Gowers `U^3` inverse theorems,
regularity or rank bounds for quadratic factors, or density bounds for 4-AP-free subsets.
-/

namespace Erdos142.M03FiberwiseCollectiveQuadLift

/-! ### Part 1: Finite Sums over `Int`, Weighted `Int` Cauchy-Schwarz & `F_5^n` Group Arithmetic -/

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

theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum, intFinSum_const c k, Int.natCast_succ]
    grind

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

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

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

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hs : ∀ k, intFinSum f (5 * m + k) =
        intFinSum f (5 * m) + intFinSum (fun r => f (r + 5 * m)) k := by
      intro k
      induction k with
      | zero => simp [intFinSum]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [intFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        omega
    rw [Nat.mul_succ, hs 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by grind
    omega

/-- Weighted `Int` Cauchy-Schwarz without square roots:
    for `p >= 0`, `(∑_i p_i x_i)^2 <= (∑_i p_i) * (∑_i p_i x_i^2)`. -/
theorem int_weighted_cs (M : Nat) (p x : Nat → Int) (hp : ∀ i, i < M → 0 <= p i) :
    (intFinSum (fun i => p i * x i) M) * (intFinSum (fun i => p i * x i) M) <=
    (intFinSum p M) * (intFinSum (fun i => p i * (x i * x i)) M) := by
  have hnn : 0 <= intFinSum (fun i => intFinSum (fun j => p i * p j * ((x i - x j) * (x i - x j))) M) M :=
    intFinSum_nonneg M (fun i hi =>
      intFinSum_nonneg M (fun j hj =>
        Int.mul_nonneg (Int.mul_nonneg (hp i hi) (hp j hj)) (int_sq_nonneg _)))
  have hid : intFinSum (fun i => intFinSum (fun j => p i * p j * ((x i - x j) * (x i - x j))) M) M =
      2 * ((intFinSum p M) * (intFinSum (fun i => p i * (x i * x i)) M)) -
      2 * ((intFinSum (fun i => p i * x i) M) * (intFinSum (fun i => p i * x i) M)) := by
    have hpt : ∀ i, i < M →
        intFinSum (fun j => p i * p j * ((x i - x j) * (x i - x j))) M =
        (p i * (x i * x i)) * intFinSum p M +
        (-(2 * (p i * x i))) * intFinSum (fun j => p j * x j) M +
        p i * intFinSum (fun j => p j * (x j * x j)) M := by
      intro i _
      rw [intFinSum_congr M (fun j _ => by grind : ∀ j, j < M →
            p i * p j * ((x i - x j) * (x i - x j)) =
            (p i * (x i * x i)) * p j + (-(2 * (p i * x i))) * (p j * x j) + p i * (p j * (x j * x j))),
          intFinSum_add, intFinSum_add, intFinSum_mul_left, intFinSum_mul_left, intFinSum_mul_left]
    rw [intFinSum_congr M hpt, intFinSum_add, intFinSum_add,
        intFinSum_mul_right, intFinSum_mul_right, intFinSum_mul_right]
    have hmid : intFinSum (fun i => -(2 * (p i * x i))) M =
        -(2 * intFinSum (fun i => p i * x i) M) := by
      rw [intFinSum_congr M (fun i _ => by grind : ∀ i, i < M → -(2 * (p i * x i)) = (-2) * (p i * x i)),
          intFinSum_mul_left]
      grind
    rw [hmid]
    grind
  omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    change (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) < 5 ^ (n + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Neg_lt : ∀ n x, f5Neg n x < 5 ^ n
  | 0, _ => by simp [f5Neg]
  | n + 1, x => by
    change (5 - x % 5) % 5 + 5 * f5Neg n (x / 5) < 5 ^ (n + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (5 - x % 5) (by omega : 0 < 5)
    have ih := f5Neg_lt n (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero] at hx
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    change (x % 5 + 0 % 5) % 5 + 5 * f5Add n (x / 5) (0 / 5) = x
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdiv := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    change (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) =
           (y % 5 + x % 5) % 5 + 5 * f5Add n (y / 5) (x / 5)
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    have h1 : f5Add (n + 1) x y = (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5) := rfl
    have h2 : f5Add (n + 1) y z = (y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5) := rfl
    have hm1 : f5Add (n + 1) x y % 5 = (x % 5 + y % 5) % 5 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : f5Add (n + 1) x y / 5 = f5Add n (x / 5) (y / 5) := by
      rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : f5Add (n + 1) y z % 5 = (y % 5 + z % 5) % 5 := by
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : f5Add (n + 1) y z / 5 = f5Add n (y / 5) (z / 5) := by
      rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    change (f5Add (n + 1) x y % 5 + z % 5) % 5 + 5 * f5Add n (f5Add (n + 1) x y / 5) (z / 5) =
           (x % 5 + f5Add (n + 1) y z % 5) % 5 + 5 * f5Add n (x / 5) (f5Add (n + 1) y z / 5)
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    have hn : f5Neg (n + 1) x = (5 - x % 5) % 5 + 5 * f5Neg n (x / 5) := rfl
    have hm : f5Neg (n + 1) x % 5 = (5 - x % 5) % 5 := by
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd : f5Neg (n + 1) x / 5 = f5Neg n (x / 5) := by
      rw [hn, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    change (x % 5 + f5Neg (n + 1) x % 5) % 5 + 5 * f5Add n (x / 5) (f5Neg (n + 1) x / 5) = 0
    rw [hm, hd, f5Add_neg_self n (x / 5)]
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Add_sub_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Sub n (f5Add n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

theorem f5Sub_eq_iff (n x y c : Nat) (hx : x < 5 ^ n) (hy : y < 5 ^ n) (hc : c < 5 ^ n) :
    f5Sub n y x = c ↔ y = f5Add n x c := by
  let _ := hx
  constructor
  · intro h
    rw [← h, f5Add_comm, f5Sub_add_cancel n y x hy]
  · intro h
    subst h
    rw [f5Add_comm, f5Add_sub_cancel n c x hc]

theorem intFinSum_f5_translate (f : Nat → Int) :
    ∀ n a, intFinSum (fun x => f (f5Add n x a)) (5 ^ n) = intFinSum f (5 ^ n)
  | 0, _ => by simp [intFinSum, f5Add]
  | n + 1, a => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, intFinSum_base5_split, intFinSum_base5_split]
    have hstep : ∀ r, r < 5 →
        intFinSum (fun q => f (f5Add (n + 1) (r + 5 * q) a)) (5 ^ n) =
        intFinSum (fun q => f ((r + a % 5) % 5 + 5 * q)) (5 ^ n) := by
      intro r hr
      have hre : ∀ q, q < 5 ^ n →
          f5Add (n + 1) (r + 5 * q) a = (r + a % 5) % 5 + 5 * f5Add n q (a / 5) := by
        intro q _
        change ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) =
               (r + a % 5) % 5 + 5 * f5Add n q (a / 5)
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [intFinSum_congr (5 ^ n) (fun q hq => by rw [hre q hq])]
      exact intFinSum_f5_translate (fun u => f ((r + a % 5) % 5 + 5 * u)) n (a / 5)
    rw [intFinSum_congr 5 hstep]
    let g : Nat → Int := fun r => intFinSum (fun q => f (r + 5 * q)) (5 ^ n)
    have h5 : ∀ c : Fin 5, intFinSum (fun r => g ((r + c.val) % 5)) 5 = intFinSum g 5 := by
      intro c
      match c with
      | ⟨0, _⟩ => simp [intFinSum]
      | ⟨1, _⟩ => simp [intFinSum]; omega
      | ⟨2, _⟩ => simp [intFinSum]; omega
      | ⟨3, _⟩ => simp [intFinSum]; omega
      | ⟨4, _⟩ => simp [intFinSum]; omega
    exact h5 ⟨a % 5, Nat.mod_lt a (by omega)⟩

/-! ### Part 2: Main Theorems 1 & 2 — Fiberwise-to-Quadratic Convolution & `c = 0` Collective `L^2` Identity -/

def quadAtomSum (n : Nat) (Q : Nat → Nat) (f : Nat → Int) (t : Nat) : Int :=
  intFinSum (fun x => if Q x = t then f x else 0) (5 ^ n)

def fiberSliceSum (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int) (h c : Nat) : Int :=
  intFinSum (fun x => if f5Sub d2 (Q (f5Add n x h)) (Q x) = c then f x * f (f5Add n x h) else 0) (5 ^ n)

/-- **MAIN THEOREM 1 (Exact Fiberwise-to-Quadratic Convolution Identity)**:
    For every `n, d2 : Nat`, any `Q : F_5^n → F_5^{d2}`, any `f : F_5^n → Int`, and every offset `c < 5^{d2}`:
      `∑_{h < 5^n} fiberSliceSum n d2 Q f h c = ∑_{t < 5^{d2}} quadAtomSum n Q f t * quadAtomSum n Q f (f5Add d2 t c)`. -/
theorem m03_fiberwise_to_quadratic_convolution_identity (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2) (c : Nat) (hc : c < 5 ^ d2) :
    intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n) =
    intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f (f5Add d2 t c)) (5 ^ d2) := by
  unfold fiberSliceSum
  rw [intFinSum_swap]
  have hL :
      intFinSum (fun x => intFinSum (fun h =>
        if f5Sub d2 (Q (f5Add n x h)) (Q x) = c then f x * f (f5Add n x h) else 0) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x => intFinSum (fun y =>
        if Q y = f5Add d2 (Q x) c then f x * f y else 0) (5 ^ n)) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro x hx
    rw [intFinSum_congr (5 ^ n) (fun h _ => by rw [f5Add_comm n x h])]
    rw [intFinSum_f5_translate (fun y => if f5Sub d2 (Q y) (Q x) = c then f x * f y else 0) n x]
    apply intFinSum_congr (5 ^ n)
    intro y hy
    simp only [f5Sub_eq_iff d2 (Q x) (Q y) c (hQ_lt x hx) (hQ_lt y hy) hc]
  rw [hL]
  unfold quadAtomSum
  have hR :
      intFinSum (fun t =>
        intFinSum (fun x => if Q x = t then f x else 0) (5 ^ n) *
        intFinSum (fun y => if Q y = f5Add d2 t c then f y else 0) (5 ^ n)) (5 ^ d2) =
      intFinSum (fun x => intFinSum (fun y =>
        intFinSum (fun t =>
          (if Q x = t then f x else 0) * (if Q y = f5Add d2 t c then f y else 0)) (5 ^ d2)) (5 ^ n)) (5 ^ n) := by
    have h1 : ∀ t, t < 5 ^ d2 →
        intFinSum (fun x => if Q x = t then f x else 0) (5 ^ n) *
        intFinSum (fun y => if Q y = f5Add d2 t c then f y else 0) (5 ^ n) =
        intFinSum (fun x => intFinSum (fun y =>
          (if Q x = t then f x else 0) * (if Q y = f5Add d2 t c then f y else 0)) (5 ^ n)) (5 ^ n) := by
      intro t _
      rw [← intFinSum_mul_right]
      apply intFinSum_congr (5 ^ n)
      intro x _
      rw [intFinSum_mul_left]
    rw [intFinSum_congr (5 ^ d2) h1, intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [intFinSum_swap]
  rw [hR]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  apply intFinSum_congr (5 ^ n)
  intro y _
  have hind : ∀ t, t < 5 ^ d2 →
      (if Q x = t then f x else 0) * (if Q y = f5Add d2 t c then f y else 0) =
      if t = Q x then (if Q y = f5Add d2 (Q x) c then f x * f y else 0) else 0 := by
    intro t _
    by_cases ht : t = Q x
    · subst ht
      by_cases hy' : Q y = f5Add d2 (Q x) c <;> simp [hy']
    · have hne : Q x ≠ t := Ne.symm ht
      simp [ht, hne]
  rw [intFinSum_congr (5 ^ d2) hind,
      intFinSum_indicator (fun _ => if Q y = f5Add d2 (Q x) c then f x * f y else 0) (Q x) (5 ^ d2) (hQ_lt x hx)]

/-- **MAIN THEOREM 2 (Exact `c = 0` One-Shot Collective `L^2` Energy Identity)**:
    `∑_{h < 5^n} ∑_{x : Q(x+h) = Q(x)} f(x) * f(x+h) = ∑_{t < 5^{d2}} (quadAtomSum n Q f t)^2`. -/
theorem m03_fiberwise_zero_offset_exact_L2_identity (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2) :
    intFinSum (fun h => fiberSliceSum n d2 Q f h 0) (5 ^ n) =
    intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f t) (5 ^ d2) := by
  have h := m03_fiberwise_to_quadratic_convolution_identity n d2 Q f hQ_lt 0 (Nat.pow_pos (by omega))
  rw [h]
  apply intFinSum_congr (5 ^ d2)
  intro t ht
  rw [f5Add_zero_right d2 t ht]

/-! ### Part 3: Main Theorems 3 & 4 — Offset-Agnostic Young Inequality & One-Shot Multiplicative Atom Jump -/

theorem sum_quadAtomSum_eq_total (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2) :
    intFinSum (quadAtomSum n Q f) (5 ^ d2) = intFinSum f (5 ^ n) := by
  unfold quadAtomSum
  rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  have hc : ∀ t, t < 5 ^ d2 → (if Q x = t then f x else 0) = if t = Q x then f x else 0 := by
    intro t _
    by_cases he : t = Q x <;> simp [he, eq_comm]
  rw [intFinSum_congr (5 ^ d2) hc, intFinSum_indicator (fun _ => f x) (Q x) (5 ^ d2) (hQ_lt x hx)]

/-- **MAIN THEOREM 3 (Offset-Agnostic Physical-Space Young Inequality)**:
    For any nonnegative `f >= 0` on `F_5^n` with total mass `M = ∑_x f(x)`:
      `∑_{c < 5^{d2}} (∑_{h < 5^n} fiberSliceSum n d2 Q f h c)^2 <= M^2 * ∑_{t < 5^{d2}} (quadAtomSum t)^2`. -/
theorem m03_fiberwise_young_L2_to_quad_energy (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2) (hf_nn : ∀ x, x < 5 ^ n → 0 <= f x) :
    let M := intFinSum f (5 ^ n)
    intFinSum (fun c => (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
                        (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n))) (5 ^ d2) <=
    (M * M) * intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f t) (5 ^ d2) := by
  intro M
  let a := quadAtomSum n Q f
  have ha_nn : ∀ t, t < 5 ^ d2 → 0 <= a t := fun t _ =>
    intFinSum_nonneg (5 ^ n) (fun x hx => by
      by_cases h : Q x = t
      · simp [h, hf_nn x hx]
      · simp [h])
  have ha_sum : intFinSum a (5 ^ d2) = M := sum_quadAtomSum_eq_total n d2 Q f hQ_lt
  have hstep : ∀ c, c < 5 ^ d2 →
      (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
      (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) <=
      M * intFinSum (fun t => a t * (a (f5Add d2 t c) * a (f5Add d2 t c))) (5 ^ d2) := by
    intro c hc
    rw [m03_fiberwise_to_quadratic_convolution_identity n d2 Q f hQ_lt c hc]
    have hcs := int_weighted_cs (5 ^ d2) a (fun t => a (f5Add d2 t c)) ha_nn
    rw [ha_sum] at hcs
    exact hcs
  have hsum := intFinSum_mono (5 ^ d2) hstep
  rw [intFinSum_mul_left, intFinSum_swap] at hsum
  have hinner : ∀ t, t < 5 ^ d2 →
      intFinSum (fun c => a t * (a (f5Add d2 t c) * a (f5Add d2 t c))) (5 ^ d2) =
      a t * intFinSum (fun u => a u * a u) (5 ^ d2) := by
    intro t _
    rw [intFinSum_mul_left]
    congr 1
    rw [intFinSum_congr (5 ^ d2) (fun c _ => by rw [f5Add_comm d2 t c])]
    exact intFinSum_f5_translate (fun u => a u * a u) d2 t
  rw [intFinSum_congr (5 ^ d2) hinner, intFinSum_mul_right, ha_sum] at hsum
  grind

/-- **MAIN THEOREM 4 (One-Shot Multiplicative Quadratic Atom Jump — Both `c = 0` and Young `L^2` Branches)**:
    For any `f >= 0` on `F_5^n` with total mass `M > 0`, `q >= 0`, if either:
      * (A) `c = 0` fiberwise density satisfies `(q + p) * M^2 <= q * 5^{d2} * ∑_h S(h, 0)`, or
      * (B) offset-agnostic Young `L^2` satisfies `(q + p) * M^4 <= q * 5^{d2} * ∑_c (∑_h S(h, c))^2`,
    then there exists an atom `t0 < 5^{d2}` achieving the multiplicative jump:
      `(q + p) * M <= q * 5^{d2} * quadAtomSum n Q f t0`. -/
theorem m03_oneshot_fiberwise_to_multiplicative_quad_atom_jump (n d2 : Nat) (Q : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2) (hf_nn : ∀ x, x < 5 ^ n → 0 <= f x)
    (p q : Int) (hq : 0 <= q) (hM_pos : 0 < intFinSum f (5 ^ n))
    (hfire :
      (q + p) * (intFinSum f (5 ^ n) * intFinSum f (5 ^ n)) <=
        q * ((5 ^ d2 : Nat) : Int) * intFinSum (fun h => fiberSliceSum n d2 Q f h 0) (5 ^ n) ∨
      (q + p) * ((intFinSum f (5 ^ n) * intFinSum f (5 ^ n)) * (intFinSum f (5 ^ n) * intFinSum f (5 ^ n))) <=
        q * ((5 ^ d2 : Nat) : Int) * intFinSum (fun c =>
          (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
          (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n))) (5 ^ d2)) :
    ∃ t0, t0 < 5 ^ d2 ∧ (q + p) * intFinSum f (5 ^ n) <= q * ((5 ^ d2 : Nat) : Int) * quadAtomSum n Q f t0 := by
  let M := intFinSum f (5 ^ n)
  let a := quadAtomSum n Q f
  let D : Int := ((5 ^ d2 : Nat) : Int)
  have hM_pos' : 0 < M := hM_pos
  have ha_nn : ∀ t, t < 5 ^ d2 → 0 <= a t := fun t _ =>
    intFinSum_nonneg (5 ^ n) (fun x hx => by
      by_cases h : Q x = t
      · simp [h, hf_nn x hx]
      · simp [h])
  have ha_sum : intFinSum a (5 ^ d2) = M := sum_quadAtomSum_eq_total n d2 Q f hQ_lt
  have hqD : 0 <= q * D := Int.mul_nonneg hq (Int.natCast_nonneg (5 ^ d2))
  have hL2 : (q + p) * (M * M) <= q * D * intFinSum (fun t => a t * a t) (5 ^ d2) := by
    cases hfire with
    | inl h0 =>
      rw [m03_fiberwise_zero_offset_exact_L2_identity n d2 Q f hQ_lt] at h0
      exact h0
    | inr hY =>
      have hy := m03_fiberwise_young_L2_to_quad_energy n d2 Q f hQ_lt hf_nn
      have hm := Int.mul_le_mul_of_nonneg_left hy hqD
      have hcomb : ((q + p) * (M * M)) * (M * M) <=
          (q * D * intFinSum (fun t => a t * a t) (5 ^ d2)) * (M * M) := by
        grind
      have hM2_pos : 0 < M * M := Int.mul_pos hM_pos' hM_pos'
      by_cases hle : (q + p) * (M * M) <= q * D * intFinSum (fun t => a t * a t) (5 ^ d2)
      · exact hle
      · exfalso
        have hlt := Int.mul_lt_mul_of_pos_right
          (by omega : q * D * intFinSum (fun t => a t * a t) (5 ^ d2) < (q + p) * (M * M)) hM2_pos
        omega
  have hex_max : ∀ (g : Nat → Int) K, 0 < K → ∃ i0, i0 < K ∧ ∀ i, i < K → g i <= g i0 := by
    intro g K
    induction K with
    | zero =>
      intro h
      omega
    | succ r ih =>
      intro _
      cases r with
      | zero =>
        refine ⟨0, by omega, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact Int.le_refl _
      | succ s =>
        match ih (by omega) with
        | ⟨i0, hi0, hle0⟩ =>
          by_cases hcmp : g i0 <= g (s + 1)
          · refine ⟨s + 1, by omega, fun i hi => ?_⟩
            by_cases he : i = s + 1
            · subst he
              exact Int.le_refl _
            · exact Int.le_trans (hle0 i (by omega)) hcmp
          · refine ⟨i0, by omega, fun i hi => ?_⟩
            by_cases he : i = s + 1
            · subst he
              omega
            · exact hle0 i (by omega)
  match hex_max a (5 ^ d2) (Nat.pow_pos (by omega)) with
  | ⟨t0, ht0, hmax⟩ =>
    refine ⟨t0, ht0, ?_⟩
    have hsq_le : intFinSum (fun t => a t * a t) (5 ^ d2) <= a t0 * M := by
      have hm := intFinSum_mono (5 ^ d2) (fun t ht => Int.mul_le_mul_of_nonneg_right (hmax t ht) (ha_nn t ht))
      rw [intFinSum_mul_left, ha_sum] at hm
      exact hm
    have hcomb : ((q + p) * M) * M <= (q * D * a t0) * M := by
      have hm := Int.mul_le_mul_of_nonneg_left hsq_le hqD
      grind
    by_cases hle : (q + p) * M <= q * D * a t0
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_right (by omega : q * D * a t0 < (q + p) * M) hM_pos'
      omega

/-! ### Part 4: Main Theorem 5 — Exact Zero-Codimension Linear-Drift Absorption Invariance -/

/-- **MAIN THEOREM 5 (Exact Linear-Drift Absorption — Zero Added Codimension)**:
    If `L : F_5^n → F_5^{d2}` is any additive linear map (`L(x + h) = L(x) + L(h)`), then
    `Q'(x) := f5Sub d2 (Q x) (L x)` absorbs the linear drift `L(h)` identically:
      `f5Sub d2 (Q' (x + h)) (Q' x) = 0 ↔ f5Sub d2 (Q (x + h)) (Q x) = L h`. -/
theorem m03_linear_offset_absorption_invariance (n d2 : Nat) (Q L : Nat → Nat)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2)
    (hL_lt : ∀ x, x < 5 ^ n → L x < 5 ^ d2)
    (hL_add : ∀ x h, x < 5 ^ n → h < 5 ^ n → L (f5Add n x h) = f5Add d2 (L x) (L h))
    (x h : Nat) (hx : x < 5 ^ n) (hh : h < 5 ^ n) :
    let Q' : Nat → Nat := fun y => f5Sub d2 (Q y) (L y)
    f5Sub d2 (Q' (f5Add n x h)) (Q' x) = 0 ↔ f5Sub d2 (Q (f5Add n x h)) (Q x) = L h := by
  intro Q'
  have hxh : f5Add n x h < 5 ^ n := f5Add_lt n x h
  have hQ'_lt : ∀ y, Q' y < 5 ^ d2 := fun y => f5Add_lt d2 _ _
  have h0_iff : ∀ a b, a < 5 ^ d2 → b < 5 ^ d2 → (f5Sub d2 a b = 0 ↔ a = b) := fun a b ha hb => by
    rw [f5Sub_eq_iff d2 b a 0 hb ha (Nat.pow_pos (by omega)), f5Add_zero_right d2 b hb]
  rw [h0_iff _ _ (hQ'_lt _) (hQ'_lt _)]
  rw [f5Sub_eq_iff d2 (Q x) (Q (f5Add n x h)) (L h) (hQ_lt x hx) (hQ_lt _ hxh) (hL_lt h hh)]
  dsimp only [Q']
  rw [hL_add x h hx hh]
  constructor
  · intro heq
    have h1 : f5Add d2 (f5Sub d2 (Q (f5Add n x h)) (f5Add d2 (L x) (L h))) (f5Add d2 (L x) (L h)) =
              f5Add d2 (f5Sub d2 (Q x) (L x)) (f5Add d2 (L x) (L h)) := by rw [heq]
    rw [f5Sub_add_cancel d2 _ _ (hQ_lt _ hxh), ← f5Add_assoc, f5Sub_add_cancel d2 _ _ (hQ_lt x hx)] at h1
    exact h1
  · intro heq
    rw [heq, ← f5Add_sub_cancel d2 (f5Sub d2 (Q x) (L x)) (f5Add d2 (L x) (L h)) (f5Add_lt d2 _ _)]
    congr 1
    rw [← f5Add_assoc, f5Sub_add_cancel d2 _ _ (hQ_lt x hx)]

/-! ### Part 5: Audited Supplementary Bridge, Sharpness & Non-Vacuity Theorems -/

/-- End-to-end linear-drift `L^2` bridge combining Main Theorems 2 and 5:
    summing `f(x) * f(x + h)` over the linearly drifted fibers `Q(x + h) - Q(x) = L(h)`
    equals the exact `L^2` atom energy of the drift-absorbed map `Q' = Q - L` with zero
    added codimension. -/
theorem m03_linear_drift_zero_offset_L2_identity (n d2 : Nat) (Q L : Nat → Nat) (f : Nat → Int)
    (hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2)
    (hL_lt : ∀ x, x < 5 ^ n → L x < 5 ^ d2)
    (hL_add : ∀ x h, x < 5 ^ n → h < 5 ^ n → L (f5Add n x h) = f5Add d2 (L x) (L h)) :
    let Q' : Nat → Nat := fun y => f5Sub d2 (Q y) (L y)
    intFinSum (fun h => intFinSum (fun x =>
      if f5Sub d2 (Q (f5Add n x h)) (Q x) = L h then f x * f (f5Add n x h) else 0) (5 ^ n)) (5 ^ n) =
    intFinSum (fun t => quadAtomSum n Q' f t * quadAtomSum n Q' f t) (5 ^ d2) := by
  intro Q'
  have hrew :
      intFinSum (fun h => intFinSum (fun x =>
        if f5Sub d2 (Q (f5Add n x h)) (Q x) = L h then f x * f (f5Add n x h) else 0) (5 ^ n)) (5 ^ n) =
      intFinSum (fun h => fiberSliceSum n d2 Q' f h 0) (5 ^ n) := by
    apply intFinSum_congr (5 ^ n)
    intro h hh
    unfold fiberSliceSum
    apply intFinSum_congr (5 ^ n)
    intro x hx
    have hiff := m03_linear_offset_absorption_invariance n d2 Q L hQ_lt hL_lt hL_add x h hx hh
    simp only [Q'] at hiff ⊢
    simp only [hiff]
  rw [hrew]
  exact m03_fiberwise_zero_offset_exact_L2_identity n d2 Q' f (fun _ _ => f5Add_lt d2 _ _)

/-- Exact sharpness of Main Theorem 3 (Young `L^2` inequality):
    for any `n, d2 : Nat` and any `f : Nat → Int`, the constant map `Q := fun _ => 0`
    attains equality `∑_c (∑_h S(h, c))^2 = M^2 * ∑_t a(t)^2`. -/
theorem m03_fiberwise_young_L2_sharp (n d2 : Nat) (f : Nat → Int) :
    let Q : Nat → Nat := fun _ => 0
    let M := intFinSum f (5 ^ n)
    intFinSum (fun c => (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
                        (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n))) (5 ^ d2) =
    (M * M) * intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f t) (5 ^ d2) := by
  intro Q M
  have hQ_lt : ∀ x, x < 5 ^ n → Q x < 5 ^ d2 := fun _ _ => Nat.pow_pos (by omega)
  have ha_eval : ∀ t, quadAtomSum n Q f t = if t = 0 then M else 0 := by
    intro t
    unfold quadAtomSum
    by_cases ht : t = 0
    · subst ht
      simp [Q, M]
    · have hne : (0 : Nat) ≠ t := Ne.symm ht
      simp only [Q, hne, ↓reduceIte, ht]
      exact intFinSum_zero (5 ^ n)
  have hL :
      intFinSum (fun c => (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
                          (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n))) (5 ^ d2) =
      (M * M) * (M * M) := by
    have hc_eq : ∀ c, c < 5 ^ d2 →
        (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) *
        (intFinSum (fun h => fiberSliceSum n d2 Q f h c) (5 ^ n)) =
        if c = 0 then (M * M) * (M * M) else 0 := by
      intro c hc
      rw [m03_fiberwise_to_quadratic_convolution_identity n d2 Q f hQ_lt c hc]
      have hconv : intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f (f5Add d2 t c)) (5 ^ d2) =
          if c = 0 then M * M else 0 := by
        have hterm : ∀ t, t < 5 ^ d2 →
            quadAtomSum n Q f t * quadAtomSum n Q f (f5Add d2 t c) =
            if t = 0 then (if c = 0 then M * M else 0) else 0 := by
          intro t _
          rw [ha_eval t, ha_eval (f5Add d2 t c)]
          by_cases ht : t = 0
          · subst ht
            rw [f5Add_comm d2 0 c, f5Add_zero_right d2 c hc]
            by_cases hc0 : c = 0 <;> simp [hc0]
          · simp [ht]
        rw [intFinSum_congr (5 ^ d2) hterm,
            intFinSum_indicator (fun _ => if c = 0 then M * M else 0) 0 (5 ^ d2) (Nat.pow_pos (by omega))]
      rw [hconv]
      by_cases hc0 : c = 0 <;> simp [hc0]
    rw [intFinSum_congr (5 ^ d2) hc_eq,
        intFinSum_indicator (fun _ => (M * M) * (M * M)) 0 (5 ^ d2) (Nat.pow_pos (by omega))]
  have hR : intFinSum (fun t => quadAtomSum n Q f t * quadAtomSum n Q f t) (5 ^ d2) = M * M := by
    have hterm : ∀ t, t < 5 ^ d2 → quadAtomSum n Q f t * quadAtomSum n Q f t = if t = 0 then M * M else 0 := by
      intro t _
      rw [ha_eval t]
      by_cases ht : t = 0 <;> simp [ht]
    rw [intFinSum_congr (5 ^ d2) hterm,
        intFinSum_indicator (fun _ => M * M) 0 (5 ^ d2) (Nat.pow_pos (by omega))]
  rw [hL, hR]

/-- Non-vacuity of Main Theorem 4 (Branch A, `c = 0`):
    on `F_5^1` with `Q(x) = x` and `f = (2, 1, 0, 0, 0)` (total mass `M = 3`, `∑ a^2 = 5`),
    all hypotheses hold jointly with strictly positive increment `p = 16 > 0, q = 9 > 0`
    (multiplicative factor `25/9 > 1`), yielding an atom `t0 < 5` with `75 <= 45 * a(t0)`. -/
theorem nonvacuity_m03_oneshot_branchA :
    let Q : Nat → Nat := fun x => x
    let f : Nat → Int := fun x => if x = 0 then 2 else if x = 1 then 1 else 0
    (∀ x, x < 5 ^ 1 → Q x < 5 ^ 1) ∧
    (∀ x, x < 5 ^ 1 → 0 <= f x) ∧
    (0 <= (9 : Int)) ∧
    (0 < (16 : Int)) ∧
    (0 < intFinSum f (5 ^ 1)) ∧
    ((9 + 16 : Int) * (intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1)) <=
      9 * ((5 ^ 1 : Nat) : Int) * intFinSum (fun h => fiberSliceSum 1 1 Q f h 0) (5 ^ 1)) ∧
    (∃ t0, t0 < 5 ^ 1 ∧ (9 + 16 : Int) * intFinSum f (5 ^ 1) <= 9 * ((5 ^ 1 : Nat) : Int) * quadAtomSum 1 Q f t0) := by
  intro Q f
  have hQ : ∀ x, x < 5 ^ 1 → Q x < 5 ^ 1 := fun _ hx => hx
  have hf : ∀ x, x < 5 ^ 1 → 0 <= f x := fun x _ => by
    dsimp only [f]
    split
    · omega
    · split <;> omega
  have hM : intFinSum f (5 ^ 1) = 3 := by decide
  have hS0 : intFinSum (fun h => fiberSliceSum 1 1 Q f h 0) (5 ^ 1) = 5 := by decide
  have hfireA :
      (9 + 16 : Int) * (intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1)) <=
        9 * ((5 ^ 1 : Nat) : Int) * intFinSum (fun h => fiberSliceSum 1 1 Q f h 0) (5 ^ 1) := by
    rw [hM, hS0]
    decide
  have hjump := m03_oneshot_fiberwise_to_multiplicative_quad_atom_jump 1 1 Q f hQ hf 16 9
    (by omega) (by omega) (Or.inl hfireA)
  exact ⟨hQ, hf, by omega, by omega, by omega, hfireA, hjump⟩

/-- Non-vacuity of Main Theorem 4 (Branch B, offset-agnostic Young `L^2`):
    on `F_5^1` with `Q(x) = x` and `f = (2, 1, 0, 0, 0)` (total mass `M = 3`,
    `∑_c (∑_h S(h, c))^2 = 5^2 + 2^2 + 2^2 = 33`), all hypotheses hold jointly with
    strictly positive increment `p = 84 > 0, q = 81 > 0` (multiplicative factor `165/81 > 2`),
    yielding an atom `t0 < 5` with `165 * 3 <= 81 * 5 * a(t0)`. -/
theorem nonvacuity_m03_oneshot_branchB :
    let Q : Nat → Nat := fun x => x
    let f : Nat → Int := fun x => if x = 0 then 2 else if x = 1 then 1 else 0
    (∀ x, x < 5 ^ 1 → Q x < 5 ^ 1) ∧
    (∀ x, x < 5 ^ 1 → 0 <= f x) ∧
    (0 <= (81 : Int)) ∧
    (0 < (84 : Int)) ∧
    (0 < intFinSum f (5 ^ 1)) ∧
    ((81 + 84 : Int) * ((intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1)) * (intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1))) <=
      81 * ((5 ^ 1 : Nat) : Int) * intFinSum (fun c =>
        (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1)) *
        (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1))) (5 ^ 1)) ∧
    (∃ t0, t0 < 5 ^ 1 ∧ (81 + 84 : Int) * intFinSum f (5 ^ 1) <= 81 * ((5 ^ 1 : Nat) : Int) * quadAtomSum 1 Q f t0) := by
  intro Q f
  have hQ : ∀ x, x < 5 ^ 1 → Q x < 5 ^ 1 := fun _ hx => hx
  have hf : ∀ x, x < 5 ^ 1 → 0 <= f x := fun x _ => by
    dsimp only [f]
    split
    · omega
    · split <;> omega
  have hM : intFinSum f (5 ^ 1) = 3 := by decide
  have hSY :
      intFinSum (fun c =>
        (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1)) *
        (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1))) (5 ^ 1) = 33 := by
    decide
  have hfireB :
      (81 + 84 : Int) * ((intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1)) * (intFinSum f (5 ^ 1) * intFinSum f (5 ^ 1))) <=
        81 * ((5 ^ 1 : Nat) : Int) * intFinSum (fun c =>
          (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1)) *
          (intFinSum (fun h => fiberSliceSum 1 1 Q f h c) (5 ^ 1))) (5 ^ 1) := by
    rw [hM, hSY]
    decide
  have hjump := m03_oneshot_fiberwise_to_multiplicative_quad_atom_jump 1 1 Q f hQ hf 84 81
    (by omega) (by omega) (Or.inr hfireB)
  exact ⟨hQ, hf, by omega, by omega, by omega, hfireB, hjump⟩

/-- Non-vacuity of Main Theorem 5 (Linear-Drift Absorption):
    for the nontrivial quadratic map `Q(x) = x^2 mod 5` and nonzero additive linear map
    `L(x) = 2x mod 5` on `F_5^1`, all hypotheses hold jointly and at `(x, h) = (0, 2)`
    (with nonzero drift `L(2) = 4`), both sides of the equivalence hold simultaneously. -/
theorem nonvacuity_m03_linear_offset_absorption :
    let Q : Nat → Nat := fun x => (x * x) % 5
    let L : Nat → Nat := fun x => (2 * x) % 5
    let Q' : Nat → Nat := fun y => f5Sub 1 (Q y) (L y)
    (∀ x, x < 5 ^ 1 → Q x < 5 ^ 1) ∧
    (∀ x, x < 5 ^ 1 → L x < 5 ^ 1) ∧
    (∀ x h, x < 5 ^ 1 → h < 5 ^ 1 → L (f5Add 1 x h) = f5Add 1 (L x) (L h)) ∧
    L 2 = 4 ∧
    f5Sub 1 (Q' (f5Add 1 0 2)) (Q' 0) = 0 ∧
    f5Sub 1 (Q (f5Add 1 0 2)) (Q 0) = L 2 := by
  intro Q L Q'
  have hQ : ∀ x, x < 5 ^ 1 → Q x < 5 ^ 1 := fun x _ => Nat.mod_lt (x * x) (by omega)
  have hL : ∀ x, x < 5 ^ 1 → L x < 5 ^ 1 := fun x _ => Nat.mod_lt (2 * x) (by omega)
  have hL_add : ∀ x h, x < 5 ^ 1 → h < 5 ^ 1 → L (f5Add 1 x h) = f5Add 1 (L x) (L h) := by
    intro x h hx hh
    simp only [L, f5Add]
    omega
  have hiff := m03_linear_offset_absorption_invariance 1 1 Q L hQ hL hL_add 0 2 (by omega) (by omega)
  have hrhs : f5Sub 1 (Q (f5Add 1 0 2)) (Q 0) = L 2 := by decide
  have hlhs : f5Sub 1 (Q' (f5Add 1 0 2)) (Q' 0) = 0 := hiff.mpr hrhs
  exact ⟨hQ, hL, hL_add, rfl, hlhs, hrhs⟩

end Erdos142.M03FiberwiseCollectiveQuadLift
