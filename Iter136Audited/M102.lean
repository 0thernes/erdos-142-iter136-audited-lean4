set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M102 — Exact All-`p` Fiberwise 3-AP Dual-Moment Reduction & Off-Diagonal Shift Extraction on `F_5^n`

- **Original atlas filename:** `M03_AllP_Fiberwise3AP_UnbalancingCore.lean`
- **Namespace:** `Erdos142.M03AllPFiberwise3AP`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 (determining the asymptotic behavior of `r_k(N)`, the maximum
cardinality of a `k`-AP-free subset of `{0, ..., N - 1}`) remains **OPEN**
worldwide. Nothing in this module proves a sublinear bound on `r_4(N)` or
`r_k(N)`, formalizes inverse `U^3` or density-increment theorems for 4-AP-free
sets in `F_5^n`, or resolves Erdős Problem #142.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0
Core compilation solely due to ten mechanical tactic/rewrite issues:
1. `intFinSum_swap` zero-case simplified `intFinSum _ 0` before `rw [ihr]`;
2. single-line `have he : ... := by omega; rw [he]; ...` semicolon scoping in
   `intFinSum_base5_split`;
3. missing `f5Add` unfolding in the `0`-case of `f5Add_zero_right`;
4. `unfold f5Add` in `f5Add_assoc` left inner `f5Add (n + 1)` calls folded;
5. `unfold f5Add` in `intFinSum_f5_translate` unfolded the RHS `f5Add n` into a
   raw `match`;
6. one missing `f5Add_assoc` step in `f5Mul3_add`;
7. duplicate `rw [intFinSum_swap]` in the `k = 0` case of
   `fiberT3_iter_eq_moment` rewrote the LHS back instead of swapping the RHS;
8. missing `Int.mul_comm` in `m03_all_p_fiberwise_3ap_reduction` because
   `intPow y (k + 1) = intPow y k * y`;
9. second `intFinSum_mul_left` in `m03_p2_h0_diagonal_exact_identity` matched
   the inner `indI A u` factor in the first sum instead of `N * (N - 2 * a)` in
   the second sum;
10. over-eager `simp only [intFinSum]` in `hsplit` and `push_cast; grind` cast
    mismatch in `hmax` inside `m03_p2_offdiagonal_fiber_3ap_extraction`.

No mathematical defects were found in any of the 19 original theorem statements.
All 19 original theorems are proved verbatim without weakening in standalone
zero-import Lean 4.36.0 Core. Six supplementary theorems establish:
- `intFinSum_const` and `fBal_sum_zero`: constant-sum formula and exact
  mean-zero balance `∑_{x < 5^n} fBal n A x = 0`;
- `m03_p1_fiberwise_3ap_identity` and `m03_p1_balanced_dual_sum_exact`: the
  `p = 1` (`k = 0`) dual-sum identity `∑_x dual4_f5 x = T3_f5` and its exact
  evaluation `a^3 - N * T3(A)` for `(1_A, 1_A, f_bal)`;
- `m03_p2_offdiagonal_sum_exact`: the exact off-diagonal sum identity over
  nonzero shifts `h ∈ {1, ..., 5^n - 1}`;
- `m03_p2_offdiagonal_pos_witness_line`: an explicit all-dimension (`n >= 2`)
  1D-subspace witness `L = {0, 1, 2, 3, 4} ⊂ F_5^n` proving that the
  off-diagonal right-hand side equals `100 * (5^n - 5)^2 > 0`, so
  `m03_p2_offdiagonal_fiber_3ap_extraction` non-trivially extracts a nonzero
  shift `h0` with strictly positive fiberwise 3-AP correlation.

**Exact formal boundary:** This module formalizes the exact finite-group
change-of-variables reduction of all integer moments `p = k + 1 >= 1` of the
4-AP dual function `dual4_f5` on `F_5^n` to iterated shifted fiberwise 3-AP
forms `fiberT3_iter`, the exact `h = 0` diagonal formula
`a^4 + N * (N - 2 * a) * T3(A)` for `(1_A, 1_A, f_bal)`, and discrete
pigeonhole extraction of an off-diagonal shift `0 < h0 < 5^n` for `n >= 1`. It
does not prove upper bounds on `T3_f5` or `dual4_f5`, 3-AP/4-AP inverse or
density-increment theorems, or any bound on `r_k(N)`.
-/

namespace Erdos142.M03AllPFiberwise3AP

/-! ### Part 1: Finite Sums over `Int` & Exact `F_5^n` Group Arithmetic (Bijective Translation) -/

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

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m k, intFinSum (fun i => intFinSum (fun j => F i j) k) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) k
  | 0, k => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, k => by
    simp only [intFinSum]
    rw [intFinSum_swap F m k,
        intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) k]

theorem intFinSum_base5_split (f : Nat → Int) :
    ∀ m, intFinSum f (5 * m) = intFinSum (fun r => intFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hsplit : ∀ k, intFinSum f (5 * m + k) =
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
    rw [Nat.mul_succ, hsplit 5, intFinSum_base5_split f m, ← intFinSum_add]
    apply intFinSum_congr 5
    intro r _
    simp [intFinSum]

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [Nat.pow_zero, f5Add] at hx ⊢
    omega
  | n + 1, x, hx => by
    unfold f5Add
    simp only [Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdiv := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    unfold f5Add
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 =
        (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 =
        f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)),
          Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 =
        (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 =
        f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)),
          Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

/-- Exact translation invariance of `intFinSum` over `F_5^n`: `∑_x f(x + a) = ∑_x f(x)`. -/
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
        change ((r + 5 * q) % 5 + a % 5) % 5 + 5 * f5Add n ((r + 5 * q) / 5) (a / 5) = _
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

/-! ### Part 2: Theorem 1 — Exact All-`p` Fiberwise 3-AP Reduction on `F_5^n` -/

def f5Mul2 (n x : Nat) : Nat := f5Add n x x
def f5Mul3 (n x : Nat) : Nat := f5Add n (f5Add n x x) x

theorem f5Mul2_add (n a b : Nat) :
    f5Mul2 n (f5Add n a b) = f5Add n (f5Mul2 n a) (f5Mul2 n b) := by
  unfold f5Mul2
  rw [f5Add_assoc, ← f5Add_assoc n b a b, f5Add_comm n b a, f5Add_assoc n a b b, ← f5Add_assoc]

theorem f5Mul3_add (n a b : Nat) :
    f5Mul3 n (f5Add n a b) = f5Add n (f5Mul3 n a) (f5Mul3 n b) := by
  unfold f5Mul3
  have h2 := f5Mul2_add n a b
  unfold f5Mul2 at h2
  rw [h2]
  rw [f5Add_assoc, ← f5Add_assoc n (f5Add n b b) a b, f5Add_comm n (f5Add n b b) a,
      f5Add_assoc n a (f5Add n b b) b, ← f5Add_assoc]

def dual4_f5 (n : Nat) (g1 g2 g3 : Nat → Int) (x : Nat) : Int :=
  intFinSum (fun d =>
    g1 (f5Add n x d) * g2 (f5Add n x (f5Mul2 n d)) * g3 (f5Add n x (f5Mul3 n d))) (5 ^ n)

def T3_f5 (n : Nat) (w1 w2 w3 : Nat → Int) : Int :=
  intFinSum (fun u =>
    intFinSum (fun d => w1 u * w2 (f5Add n u d) * w3 (f5Add n u (f5Mul2 n d))) (5 ^ n)) (5 ^ n)

/-- Recursive `k`-fold fiberwise 3-AP average with accumulated shifted-product functions
    `(w1, w2, w3)`:
    * `k = 0`: `T3_f5 n w1 w2 w3`
    * `k + 1`: `∑_{h < 5^n} fiberT3_iter n g1 g2 g3 k (w1 * g1(·+h)) (w2 * g2(·+2h)) (w3 * g3(·+3h))`. -/
def fiberT3_iter (n : Nat) (g1 g2 g3 : Nat → Int) :
    Nat → (Nat → Int) → (Nat → Int) → (Nat → Int) → Int
  | 0, w1, w2, w3 => T3_f5 n w1 w2 w3
  | k + 1, w1, w2, w3 =>
      intFinSum (fun h =>
        fiberT3_iter n g1 g2 g3 k
          (fun u => w1 u * g1 (f5Add n u h))
          (fun v => w2 v * g2 (f5Add n v (f5Mul2 n h)))
          (fun w => w3 w * g3 (f5Add n w (f5Mul3 n h)))) (5 ^ n)

/-- Key induction lemma: multiplying `(w1, w2, w3)` by `D(x)^k` inside `∑_{x, d}`
    equals `fiberT3_iter`. -/
theorem fiberT3_iter_eq_moment (n : Nat) (g1 g2 g3 : Nat → Int) :
    ∀ k (w1 w2 w3 : Nat → Int),
      intFinSum (fun x => intFinSum (fun d =>
        w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d)) *
        intPow (dual4_f5 n g1 g2 g3 x) k) (5 ^ n)) (5 ^ n) =
      fiberT3_iter n g1 g2 g3 k w1 w2 w3
  | 0, w1, w2, w3 => by
    simp only [intPow, Int.mul_one, fiberT3_iter]
    unfold T3_f5
    rw [intFinSum_swap (fun x d =>
          w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d))),
        intFinSum_swap (fun u d => w1 u * w2 (f5Add n u d) * w3 (f5Add n u (f5Mul2 n d)))]
    apply intFinSum_congr (5 ^ n)
    intro d _
    have hre : ∀ x, x < 5 ^ n →
        w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d)) =
        w1 (f5Add n x d) * w2 (f5Add n (f5Add n x d) d) *
          w3 (f5Add n (f5Add n x d) (f5Mul2 n d)) := by
      intro x _
      unfold f5Mul2 f5Mul3
      rw [f5Add_assoc n x d d, f5Add_assoc n x d (f5Add n d d), ← f5Add_assoc n d d d]
    rw [intFinSum_congr (5 ^ n) hre]
    exact intFinSum_f5_translate
      (fun u => w1 u * w2 (f5Add n u d) * w3 (f5Add n u (f5Mul2 n d))) n d
  | k + 1, w1, w2, w3 => by
    unfold fiberT3_iter
    have hexp : ∀ x, x < 5 ^ n →
        intFinSum (fun d =>
          w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d)) *
          intPow (dual4_f5 n g1 g2 g3 x) (k + 1)) (5 ^ n) =
        intFinSum (fun h =>
          intFinSum (fun d =>
            (w1 (f5Add n x d) * g1 (f5Add n (f5Add n x d) h)) *
            (w2 (f5Add n x (f5Mul2 n d)) * g2 (f5Add n (f5Add n x (f5Mul2 n d)) (f5Mul2 n h))) *
            (w3 (f5Add n x (f5Mul3 n d)) * g3 (f5Add n (f5Add n x (f5Mul3 n d)) (f5Mul3 n h))) *
            intPow (dual4_f5 n g1 g2 g3 x) k) (5 ^ n)) (5 ^ n) := by
      intro x _
      rw [intFinSum_swap (fun h d =>
        (w1 (f5Add n x d) * g1 (f5Add n (f5Add n x d) h)) *
        (w2 (f5Add n x (f5Mul2 n d)) * g2 (f5Add n (f5Add n x (f5Mul2 n d)) (f5Mul2 n h))) *
        (w3 (f5Add n x (f5Mul3 n d)) * g3 (f5Add n (f5Add n x (f5Mul3 n d)) (f5Mul3 n h))) *
        intPow (dual4_f5 n g1 g2 g3 x) k)]
      apply intFinSum_congr (5 ^ n)
      intro d _
      simp only [intPow]
      have hfactor :
          w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d)) *
            (intPow (dual4_f5 n g1 g2 g3 x) k * dual4_f5 n g1 g2 g3 x) =
          (w1 (f5Add n x d) * w2 (f5Add n x (f5Mul2 n d)) * w3 (f5Add n x (f5Mul3 n d)) *
            intPow (dual4_f5 n g1 g2 g3 x) k) *
            dual4_f5 n g1 g2 g3 x := by grind
      rw [hfactor]
      unfold dual4_f5
      rw [← intFinSum_mul_left]
      rw [← intFinSum_f5_translate _ n d]
      apply intFinSum_congr (5 ^ n)
      intro h _
      have e1 : f5Add n x (f5Add n h d) = f5Add n (f5Add n x d) h := by
        rw [f5Add_comm n h d, f5Add_assoc]
      have e2 : f5Add n x (f5Mul2 n (f5Add n h d)) =
          f5Add n (f5Add n x (f5Mul2 n d)) (f5Mul2 n h) := by
        rw [f5Add_comm n h d, f5Mul2_add, f5Add_assoc]
      have e3 : f5Add n x (f5Mul3 n (f5Add n h d)) =
          f5Add n (f5Add n x (f5Mul3 n d)) (f5Mul3 n h) := by
        rw [f5Add_comm n h d, f5Mul3_add, f5Add_assoc]
      rw [e1, e2, e3]
      grind
    rw [intFinSum_congr (5 ^ n) hexp, intFinSum_swap]
    apply intFinSum_congr (5 ^ n)
    intro h _
    exact fiberT3_iter_eq_moment n g1 g2 g3 k
      (fun u => w1 u * g1 (f5Add n u h))
      (fun v => w2 v * g2 (f5Add n v (f5Mul2 n h)))
      (fun w => w3 w * g3 (f5Add n w (f5Mul3 n h)))

/-- **Main Theorem 1 (Exact All-`p` Fiberwise 3-AP Reduction on `F_5^n`, ∀ `p >= 1`)**:
    For every `p >= 1` (`p = k + 1`), every `n : Nat`, and every `g1, g2, g3 : Nat → Int`:
      `∑_{x < 5^n} (dual4_f5 n g1 g2 g3 x)^(k + 1) = fiberT3_iter n g1 g2 g3 k g1 g2 g3`. -/
theorem m03_all_p_fiberwise_3ap_reduction (n k : Nat) (g1 g2 g3 : Nat → Int) :
    intFinSum (fun x => intPow (dual4_f5 n g1 g2 g3 x) (k + 1)) (5 ^ n) =
    fiberT3_iter n g1 g2 g3 k g1 g2 g3 := by
  have h1 := fiberT3_iter_eq_moment n g1 g2 g3 k g1 g2 g3
  rw [← h1]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [intFinSum_mul_right]
  simp only [intPow]
  exact Int.mul_comm _ _

/-- Special case `p = 2` (`k = 1`) written out explicitly as a 1-variable sum over `h < 5^n`. -/
theorem m03_p2_fiberwise_3ap_identity (n : Nat) (g1 g2 g3 : Nat → Int) :
    intFinSum (fun x => (dual4_f5 n g1 g2 g3 x) * (dual4_f5 n g1 g2 g3 x)) (5 ^ n) =
    intFinSum (fun h =>
      T3_f5 n
        (fun u => g1 u * g1 (f5Add n u h))
        (fun v => g2 v * g2 (f5Add n v (f5Mul2 n h)))
        (fun w => g3 w * g3 (f5Add n w (f5Mul3 n h)))) (5 ^ n) := by
  have h := m03_all_p_fiberwise_3ap_reduction n 1 g1 g2 g3
  unfold fiberT3_iter at h
  have hsq : ∀ x, intPow (dual4_f5 n g1 g2 g3 x) 2 =
      dual4_f5 n g1 g2 g3 x * dual4_f5 n g1 g2 g3 x := fun x => by simp [intPow]
  rw [intFinSum_congr (5 ^ n) (fun x _ => hsq x)] at h
  exact h

/-! ### Part 3: Exact `h = 0` Diagonal Identity & Unconditional Off-Diagonal `h0 ≠ 0` Extraction -/

def indI (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0

def fBal (n : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  intFinSum (indI A) (5 ^ n) - ((5 ^ n : Nat) : Int) * indI A x

/-- **Main Theorem 2 (Exact `h = 0` Diagonal Identity)**:
    For every `n : Nat` and every `A : Nat → Bool` on `F_5^n` (`N = 5^n`, `a = |A|`):
      `T_3(1_A, 1_A, f_bal^2) = a^4 + N * (N - 2 * a) * T_3(A)`. -/
theorem m03_p2_h0_diagonal_exact_identity (n : Nat) (A : Nat → Bool) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let a : Int := intFinSum (indI A) (5 ^ n)
    T3_f5 n (fun u => indI A u * indI A (f5Add n u 0))
            (fun v => indI A v * indI A (f5Add n v (f5Mul2 n 0)))
            (fun w => fBal n A w * fBal n A (f5Add n w (f5Mul3 n 0))) =
    a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI A) (indI A) (indI A) := by
  intro N a
  unfold T3_f5
  have h2z : f5Mul2 n 0 = 0 := by
    unfold f5Mul2
    exact f5Add_zero_right n 0 (Nat.pow_pos (by omega))
  have h3z : f5Mul3 n 0 = 0 := by
    unfold f5Mul3
    rw [f5Add_zero_right n 0 (Nat.pow_pos (by omega)),
        f5Add_zero_right n 0 (Nat.pow_pos (by omega))]
  have hterm : ∀ u, u < 5 ^ n → ∀ d, d < 5 ^ n →
      (indI A u * indI A (f5Add n u 0)) *
        (indI A (f5Add n u d) * indI A (f5Add n (f5Add n u d) (f5Mul2 n 0))) *
        (fBal n A (f5Add n u (f5Mul2 n d)) *
          fBal n A (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n 0))) =
      (a * a) * (indI A u * indI A (f5Add n u d)) +
      (N * (N - 2 * a)) * (indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d))) := by
    intro u hu d _
    rw [h2z, h3z, f5Add_zero_right n u hu,
        f5Add_zero_right n (f5Add n u d) (f5Add_lt n u d),
        f5Add_zero_right n (f5Add n u (f5Mul2 n d)) (f5Add_lt n u (f5Mul2 n d))]
    have hsq1 : ∀ x, indI A x * indI A x = indI A x := fun x => by
      unfold indI
      cases A x <;> simp
    have hsqf : ∀ x, fBal n A x * fBal n A x = a * a + N * (N - 2 * a) * indI A x := fun x => by
      unfold fBal indI
      change (a - N * (if A x then 1 else 0)) * (a - N * (if A x then 1 else 0)) = _
      cases A x <;> simp <;> grind
    rw [hsq1 u, hsq1 (f5Add n u d), hsqf (f5Add n u (f5Mul2 n d))]
    grind
  have hinner : ∀ u, u < 5 ^ n →
      intFinSum (fun d =>
        (indI A u * indI A (f5Add n u 0)) *
          (indI A (f5Add n u d) * indI A (f5Add n (f5Add n u d) (f5Mul2 n 0))) *
          (fBal n A (f5Add n u (f5Mul2 n d)) *
            fBal n A (f5Add n (f5Add n u (f5Mul2 n d)) (f5Mul3 n 0)))) (5 ^ n) =
      (a * a) * (indI A u * a) +
      (N * (N - 2 * a)) *
        intFinSum (fun d => indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d)))
          (5 ^ n) := by
    intro u hu
    rw [intFinSum_congr (5 ^ n) (hterm u hu), intFinSum_add]
    rw [intFinSum_mul_left (a * a),
        intFinSum_mul_left (N * (N - 2 * a)),
        intFinSum_mul_left (indI A u)]
    have htr : intFinSum (fun d => indI A (f5Add n u d)) (5 ^ n) = a := by
      have hcomm : intFinSum (fun d => indI A (f5Add n u d)) (5 ^ n) =
          intFinSum (fun d => indI A (f5Add n d u)) (5 ^ n) :=
        intFinSum_congr (5 ^ n) (fun d _ => by rw [f5Add_comm n u d])
      rw [hcomm]
      exact intFinSum_f5_translate (indI A) n u
    rw [htr]
  rw [intFinSum_congr (5 ^ n) hinner, intFinSum_add,
      intFinSum_mul_left (a * a),
      intFinSum_mul_left (N * (N - 2 * a)),
      intFinSum_mul_right a]
  change (a * a) * (a * a) +
    N * (N - 2 * a) * intFinSum (fun u =>
      intFinSum (fun d => indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d)))
        (5 ^ n)) (5 ^ n) = _
  grind

/-- Exact off-diagonal sum identity over all nonzero shifts `h ∈ {1, ..., 5^n - 1}`. -/
theorem m03_p2_offdiagonal_sum_exact (n : Nat) (hn : 1 <= n) (A : Nat → Bool) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let a : Int := intFinSum (indI A) (5 ^ n)
    intFinSum (fun r =>
      T3_f5 n (fun u => indI A u * indI A (f5Add n u (r + 1)))
              (fun v => indI A v * indI A (f5Add n v (f5Mul2 n (r + 1))))
              (fun w => fBal n A w * fBal n A (f5Add n w (f5Mul3 n (r + 1))))) (5 ^ n - 1) =
    intFinSum (fun x => dual4_f5 n (indI A) (indI A) (fBal n A) x *
                        dual4_f5 n (indI A) (indI A) (fBal n A) x) (5 ^ n) -
    (a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI A) (indI A) (indI A)) := by
  intro N a
  let F : Nat → Int := fun h =>
    T3_f5 n (fun u => indI A u * indI A (f5Add n u h))
            (fun v => indI A v * indI A (f5Add n v (f5Mul2 n h)))
            (fun w => fBal n A w * fBal n A (f5Add n w (f5Mul3 n h)))
  have hid := m03_p2_fiberwise_3ap_identity n (indI A) (indI A) (fBal n A)
  have hdiag := m03_p2_h0_diagonal_exact_identity n A
  have hpos : 2 <= 5 ^ n := by
    have h1 : 5 ^ 1 <= 5 ^ n := Nat.pow_le_pow_right (by omega) hn
    simp at h1
    omega
  have hsplit : ∀ (g : Nat → Int) k,
      intFinSum g (k + 1) = g 0 + intFinSum (fun r => g (r + 1)) k := by
    intro g k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih =>
      have hl : intFinSum g ((q + 1) + 1) = intFinSum g (q + 1) + g (q + 1) := rfl
      have hr : intFinSum (fun r => g (r + 1)) (q + 1) =
          intFinSum (fun r => g (r + 1)) q + g (q + 1) := rfl
      rw [hl, hr, ih]
      omega
  have h5_eq : 5 ^ n = (5 ^ n - 1) + 1 := by omega
  have hs := hsplit F (5 ^ n - 1)
  rw [← h5_eq] at hs
  have hf0 : F 0 = a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI A) (indI A) (indI A) := hdiag
  change intFinSum (fun x =>
    dual4_f5 n (indI A) (indI A) (fBal n A) x *
    dual4_f5 n (indI A) (indI A) (fBal n A) x) (5 ^ n) = intFinSum F (5 ^ n) at hid
  change intFinSum (fun r => F (r + 1)) (5 ^ n - 1) = _
  omega

/-- **Main Theorem 3 (Unconditional Off-Diagonal Nonzero Shift `h0 ≠ 0` Extraction on `F_5^n`)**:
    For every `n >= 1` (`5^n >= 5`) and every `A : Nat → Bool` on `F_5^n`, there
    exists a nonzero shift `h0` (`0 < h0 < 5^n`) achieving:
      `(5^n - 1) * T_3(A ∩ (A - h0), A ∩ (A - 2*h0), Δ_{3*h0} f_bal) >= ∑_x S_bal(x)^2 - (|A|^4 + N*(N - 2*|A|)*T_3(A))`. -/
theorem m03_p2_offdiagonal_fiber_3ap_extraction (n : Nat) (hn : 1 <= n) (A : Nat → Bool) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let a : Int := intFinSum (indI A) (5 ^ n)
    ∃ h0 : Nat, 0 < h0 ∧ h0 < 5 ^ n ∧
      (N - 1) * T3_f5 n (fun u => indI A u * indI A (f5Add n u h0))
                        (fun v => indI A v * indI A (f5Add n v (f5Mul2 n h0)))
                        (fun w => fBal n A w * fBal n A (f5Add n w (f5Mul3 n h0))) >=
      intFinSum (fun x => dual4_f5 n (indI A) (indI A) (fBal n A) x * dual4_f5 n (indI A) (indI A) (fBal n A) x) (5 ^ n) -
      (a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI A) (indI A) (indI A)) := by
  intro N a
  let F : Nat → Int := fun h =>
    T3_f5 n (fun u => indI A u * indI A (f5Add n u h))
            (fun v => indI A v * indI A (f5Add n v (f5Mul2 n h)))
            (fun w => fBal n A w * fBal n A (f5Add n w (f5Mul3 n h)))
  have hpos : 2 <= 5 ^ n := by
    have h1 : 5 ^ 1 <= 5 ^ n := Nat.pow_le_pow_right (by omega) hn
    simp at h1
    omega
  have hsum_nz : intFinSum (fun r => F (r + 1)) (5 ^ n - 1) =
      intFinSum (fun x => dual4_f5 n (indI A) (indI A) (fBal n A) x *
                          dual4_f5 n (indI A) (indI A) (fBal n A) x) (5 ^ n) -
      (a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI A) (indI A) (indI A)) :=
    m03_p2_offdiagonal_sum_exact n hn A
  have hmax : ∀ (g : Nat → Int) k, 1 <= k → ∃ r0, r0 < k ∧ intFinSum g k <= (k : Int) * g r0 := by
    intro g k
    induction k with
    | zero =>
      intro h
      omega
    | succ q ih =>
      intro _
      cases q with
      | zero => exact ⟨0, by omega, by simp [intFinSum]⟩
      | succ t =>
        match ih (by omega) with
        | ⟨r0, hr0, hle0⟩ =>
          have hcast_succ : ((t + 2 : Nat) : Int) = ((t + 1 : Nat) : Int) + 1 := by omega
          have hstep : intFinSum g (t + 2) = intFinSum g (t + 1) + g (t + 1) := rfl
          match Int.le_total (g r0) (g (t + 1)) with
          | Or.inl hcmp =>
            refine ⟨t + 1, by omega, ?_⟩
            have hm : ((t + 1 : Nat) : Int) * g r0 <= ((t + 1 : Nat) : Int) * g (t + 1) :=
              Int.mul_le_mul_of_nonneg_left hcmp (by omega)
            rw [hstep, hcast_succ, Int.add_mul, Int.one_mul]
            omega
          | Or.inr hcmp =>
            refine ⟨r0, by omega, ?_⟩
            rw [hstep, hcast_succ, Int.add_mul, Int.one_mul]
            omega
  match hmax (fun r => F (r + 1)) (5 ^ n - 1) (by omega) with
  | ⟨r0, hr0, hle0⟩ =>
    refine ⟨r0 + 1, by omega, by omega, ?_⟩
    have hcast : ((5 ^ n - 1 : Nat) : Int) = N - 1 := by
      have hsub := Int.ofNat_sub (by omega : 1 <= 5 ^ n)
      omega
    rw [hcast, hsum_nz] at hle0
    exact hle0

/-! ### Part 4: Supplementary Balance, `p = 1` Evaluation, and All-Dimension (`n >= 2`) Positive-Extraction Witness -/

/-- Exact constant sum helper over `Int`. -/
theorem intFinSum_const (c : Int) : ∀ k, intFinSum (fun _ => c) k = (k : Int) * c
  | 0 => by simp [intFinSum]
  | k + 1 => by
    simp only [intFinSum]
    rw [intFinSum_const c k]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- The scaled balanced function `fBal n A` is exact mean-zero on `F_5^n`. -/
theorem fBal_sum_zero (n : Nat) (A : Nat → Bool) :
    intFinSum (fBal n A) (5 ^ n) = 0 := by
  unfold fBal
  have hsub : ∀ (f g : Nat → Int) k,
      intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k := by
    intro f g k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih =>
      simp only [intFinSum]
      rw [ih]
      omega
  rw [hsub, intFinSum_const, intFinSum_mul_left]
  omega

/-- Special case `p = 1` (`k = 0`) of `m03_all_p_fiberwise_3ap_reduction`:
    `∑_x dual4_f5 n g1 g2 g3 x = T3_f5 n g1 g2 g3`. -/
theorem m03_p1_fiberwise_3ap_identity (n : Nat) (g1 g2 g3 : Nat → Int) :
    intFinSum (fun x => dual4_f5 n g1 g2 g3 x) (5 ^ n) = T3_f5 n g1 g2 g3 := by
  have h := m03_all_p_fiberwise_3ap_reduction n 0 g1 g2 g3
  unfold fiberT3_iter at h
  have h1 : ∀ x, intPow (dual4_f5 n g1 g2 g3 x) 1 = dual4_f5 n g1 g2 g3 x := fun x => by
    simp [intPow]
  rw [intFinSum_congr (5 ^ n) (fun x _ => h1 x)] at h
  exact h

/-- Exact first-moment evaluation for `(1_A, 1_A, f_bal)`:
    `∑_{x < 5^n} dual4_f5 n (indI A) (indI A) (fBal n A) x = a^3 - N * T3(A)`. -/
theorem m03_p1_balanced_dual_sum_exact (n : Nat) (A : Nat → Bool) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let a : Int := intFinSum (indI A) (5 ^ n)
    intFinSum (fun x => dual4_f5 n (indI A) (indI A) (fBal n A) x) (5 ^ n) =
    a * a * a - N * T3_f5 n (indI A) (indI A) (indI A) := by
  intro N a
  rw [m03_p1_fiberwise_3ap_identity]
  unfold T3_f5
  have hsub : ∀ (f g : Nat → Int) k,
      intFinSum (fun i => f i - g i) k = intFinSum f k - intFinSum g k := by
    intro f g k
    induction k with
    | zero => simp [intFinSum]
    | succ q ih =>
      simp only [intFinSum]
      rw [ih]
      omega
  have hinner : ∀ u, u < 5 ^ n →
      intFinSum (fun d =>
        indI A u * indI A (f5Add n u d) * fBal n A (f5Add n u (f5Mul2 n d))) (5 ^ n) =
      a * (indI A u * a) -
      N * intFinSum (fun d => indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d)))
            (5 ^ n) := by
    intro u _
    have hpt : ∀ d, d < 5 ^ n →
        indI A u * indI A (f5Add n u d) * fBal n A (f5Add n u (f5Mul2 n d)) =
        a * (indI A u * indI A (f5Add n u d)) -
        N * (indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d))) := by
      intro d _
      unfold fBal
      change indI A u * indI A (f5Add n u d) * (a - N * indI A (f5Add n u (f5Mul2 n d))) = _
      grind
    rw [intFinSum_congr (5 ^ n) hpt, hsub, intFinSum_mul_left a, intFinSum_mul_left N,
        intFinSum_mul_left (indI A u)]
    have htr : intFinSum (fun d => indI A (f5Add n u d)) (5 ^ n) = a := by
      rw [intFinSum_congr (5 ^ n) (fun d _ => by rw [f5Add_comm n u d])]
      exact intFinSum_f5_translate (indI A) n u
    rw [htr]
  rw [intFinSum_congr (5 ^ n) hinner, hsub, intFinSum_mul_left a, intFinSum_mul_left N,
      intFinSum_mul_right a]
  change a * (a * a) -
    N * intFinSum (fun u =>
      intFinSum (fun d => indI A u * indI A (f5Add n u d) * indI A (f5Add n u (f5Mul2 n d)))
        (5 ^ n)) (5 ^ n) = _
  grind

/-- The 1D coordinate subspace `L = {0, 1, 2, 3, 4} ⊂ F_5^n` (for `n >= 1`). -/
def lineF5 (x : Nat) : Bool := decide (x < 5)

/-- Explicit all-dimension (`n >= 2`) witness showing that the off-diagonal RHS of
    `m03_p2_offdiagonal_fiber_3ap_extraction` equals `100 * (5^n - 5)^2 > 0` on
    `L = {0, 1, 2, 3, 4} ⊂ F_5^n`, hence extracting a nonzero shift `h0` with
    strictly positive fiberwise 3-AP correlation. -/
theorem m03_p2_offdiagonal_pos_witness_line (n : Nat) (hn : 2 <= n) :
    let N : Int := ((5 ^ n : Nat) : Int)
    let a : Int := intFinSum (indI lineF5) (5 ^ n)
    intFinSum (fun x => dual4_f5 n (indI lineF5) (indI lineF5) (fBal n lineF5) x *
                        dual4_f5 n (indI lineF5) (indI lineF5) (fBal n lineF5) x) (5 ^ n) -
    (a * a * a * a + N * (N - 2 * a) * T3_f5 n (indI lineF5) (indI lineF5) (indI lineF5)) =
    100 * (N - 5) * (N - 5) ∧
    ∃ h0 : Nat, 0 < h0 ∧ h0 < 5 ^ n ∧
      0 < T3_f5 n (fun u => indI lineF5 u * indI lineF5 (f5Add n u h0))
                  (fun v => indI lineF5 v * indI lineF5 (f5Add n v (f5Mul2 n h0)))
                  (fun w => fBal n lineF5 w * fBal n lineF5 (f5Add n w (f5Mul3 n h0))) := by
  intro N a
  cases n with
  | zero => omega
  | succ m =>
    have hm1 : 1 <= m := by omega
    have h5m_ge5 : 5 <= 5 ^ m := by
      have h1 : 5 ^ 1 <= 5 ^ m := Nat.pow_le_pow_right (by omega) hm1
      simpa using h1
    have h5n_ge25 : 25 <= 5 ^ (m + 1) := by
      rw [Nat.pow_succ]
      omega
    -- Zero-addition and line-closure helpers for `F_5^(m + 1)`
    have hf5_zero_left : ∀ k x, x < 5 ^ k → f5Add k 0 x = x := by
      intro k x hx
      rw [f5Add_comm]
      exact f5Add_zero_right k x hx
    have hf5_add_lt5 : ∀ x y, x < 5 → y < 5 → f5Add (m + 1) x y < 5 := by
      intro x y hx hy
      change (x % 5 + y % 5) % 5 + 5 * f5Add m (x / 5) (y / 5) < 5
      have hx0 : x / 5 = 0 := Nat.div_eq_of_lt hx
      have hy0 : y / 5 = 0 := Nat.div_eq_of_lt hy
      rw [hx0, hy0, f5Add_zero_right m 0 (Nat.pow_pos (by omega))]
      have hmod := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
      omega
    have hf5_div5 : ∀ x y, f5Add (m + 1) x y / 5 = f5Add m (x / 5) (y / 5) := by
      intro x y
      change ((x % 5 + y % 5) % 5 + 5 * f5Add m (x / 5) (y / 5)) / 5 = f5Add m (x / 5) (y / 5)
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)),
          Nat.zero_add]
    have hf5_lt5_iff_div0 : ∀ x y, f5Add (m + 1) x y < 5 ↔ f5Add m (x / 5) (y / 5) = 0 := by
      intro x y
      change (x % 5 + y % 5) % 5 + 5 * f5Add m (x / 5) (y / 5) < 5 ↔ f5Add m (x / 5) (y / 5) = 0
      have hmod := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
      omega
    have hsum_cut : ∀ (g : Nat → Int) k, 5 <= k → (∀ i, 5 <= i → i < k → g i = 0) →
        intFinSum g k = intFinSum g 5 := by
      intro g k hk hz
      induction k with
      | zero => omega
      | succ q ih =>
        by_cases hq : 5 <= q
        · simp only [intFinSum]
          rw [hz q hq (Nat.lt_succ_self q), Int.add_zero]
          exact ih hq (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))
        · have hq5 : q + 1 = 5 := by omega
          rw [hq5]
    -- Cardinality `a = |lineF5| = 5`
    have ha5 : a = 5 := by
      have hcut := hsum_cut (indI lineF5) (5 ^ (m + 1)) (by omega) (fun i hi _ => by
        unfold indI lineF5
        have hnot : ¬ (i < 5) := by omega
        simp [hnot])
      change intFinSum (indI lineF5) (5 ^ (m + 1)) = 5
      rw [hcut]
      simp [intFinSum, indI, lineF5]
    -- `T3_f5 lineF5 = 25`
    have hT3 : T3_f5 (m + 1) (indI lineF5) (indI lineF5) (indI lineF5) = 25 := by
      unfold T3_f5
      have houter := hsum_cut (fun u =>
        intFinSum (fun d =>
          indI lineF5 u * indI lineF5 (f5Add (m + 1) u d) *
          indI lineF5 (f5Add (m + 1) u (f5Mul2 (m + 1) d))) (5 ^ (m + 1))) (5 ^ (m + 1)) (by omega)
        (fun u hu _ => by
          have h0 : ∀ d, d < 5 ^ (m + 1) →
              indI lineF5 u * indI lineF5 (f5Add (m + 1) u d) *
              indI lineF5 (f5Add (m + 1) u (f5Mul2 (m + 1) d)) = 0 := by
            intro d _
            unfold indI lineF5
            have hnot : ¬ (u < 5) := by omega
            simp [hnot]
          rw [intFinSum_congr (5 ^ (m + 1)) h0, intFinSum_zero])
      rw [houter]
      have hinner5 : ∀ u, u < 5 →
          intFinSum (fun d =>
            indI lineF5 u * indI lineF5 (f5Add (m + 1) u d) *
            indI lineF5 (f5Add (m + 1) u (f5Mul2 (m + 1) d))) (5 ^ (m + 1)) = 5 := by
        intro u hu
        have hcut := hsum_cut (fun d =>
          indI lineF5 u * indI lineF5 (f5Add (m + 1) u d) *
          indI lineF5 (f5Add (m + 1) u (f5Mul2 (m + 1) d))) (5 ^ (m + 1)) (by omega)
          (fun d hd1 hd2 => by
            have hnot_ud : ¬ (f5Add (m + 1) u d < 5) := by
              intro hlt
              have h0 := (hf5_lt5_iff_div0 u d).mp hlt
              have hu0 : u / 5 = 0 := Nat.div_eq_of_lt hu
              have hd_lt : d / 5 < 5 ^ m := by
                rw [Nat.pow_succ] at hd2
                exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hd2
              rw [hu0, hf5_zero_left m (d / 5) hd_lt] at h0
              omega
            unfold indI lineF5
            simp [hnot_ud])
        rw [hcut]
        have hones : ∀ d, d < 5 →
            indI lineF5 u * indI lineF5 (f5Add (m + 1) u d) *
            indI lineF5 (f5Add (m + 1) u (f5Mul2 (m + 1) d)) = 1 := by
          intro d hd
          have h1 : f5Add (m + 1) u d < 5 := hf5_add_lt5 u d hu hd
          have h2 : f5Mul2 (m + 1) d < 5 := hf5_add_lt5 d d hd hd
          have h3 : f5Add (m + 1) u (f5Mul2 (m + 1) d) < 5 := hf5_add_lt5 u _ hu h2
          unfold indI lineF5
          simp [hu, h1, h3]
        rw [intFinSum_congr 5 hones, intFinSum_const]
        omega
      rw [intFinSum_congr 5 hinner5, intFinSum_const]
      omega
    -- Exact `dual4_f5` values: `5 * (5 - N)` on `x < 5` and `0` on `5 <= x < 5^(m+1)`
    have hdual_lt5 : ∀ x, x < 5 →
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x = 5 * (5 - N) := by
      intro x hx
      unfold dual4_f5
      have hcut := hsum_cut (fun d =>
        indI lineF5 (f5Add (m + 1) x d) * indI lineF5 (f5Add (m + 1) x (f5Mul2 (m + 1) d)) *
        fBal (m + 1) lineF5 (f5Add (m + 1) x (f5Mul3 (m + 1) d))) (5 ^ (m + 1)) (by omega)
        (fun d hd1 hd2 => by
          have hnot_xd : ¬ (f5Add (m + 1) x d < 5) := by
            intro hlt
            have h0 := (hf5_lt5_iff_div0 x d).mp hlt
            have hx0 : x / 5 = 0 := Nat.div_eq_of_lt hx
            have hd_lt : d / 5 < 5 ^ m := by
              rw [Nat.pow_succ] at hd2
              exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hd2
            rw [hx0, hf5_zero_left m (d / 5) hd_lt] at h0
            omega
          unfold indI lineF5
          simp [hnot_xd])
      rw [hcut]
      have hval : ∀ d, d < 5 →
          indI lineF5 (f5Add (m + 1) x d) * indI lineF5 (f5Add (m + 1) x (f5Mul2 (m + 1) d)) *
          fBal (m + 1) lineF5 (f5Add (m + 1) x (f5Mul3 (m + 1) d)) = 5 - N := by
        intro d hd
        have h1 : f5Add (m + 1) x d < 5 := hf5_add_lt5 x d hx hd
        have h2d : f5Mul2 (m + 1) d < 5 := hf5_add_lt5 d d hd hd
        have h2 : f5Add (m + 1) x (f5Mul2 (m + 1) d) < 5 := hf5_add_lt5 x _ hx h2d
        have h3d : f5Mul3 (m + 1) d < 5 := hf5_add_lt5 _ d h2d hd
        have h3 : f5Add (m + 1) x (f5Mul3 (m + 1) d) < 5 := hf5_add_lt5 x _ hx h3d
        unfold fBal
        change indI lineF5 (f5Add (m + 1) x d) * indI lineF5 (f5Add (m + 1) x (f5Mul2 (m + 1) d)) *
          (a - N * indI lineF5 (f5Add (m + 1) x (f5Mul3 (m + 1) d))) = 5 - N
        rw [ha5]
        unfold indI lineF5
        simp [h1, h2, h3]
      rw [intFinSum_congr 5 hval, intFinSum_const]
      omega
    have hdual_ge5 : ∀ x, 5 <= x → x < 5 ^ (m + 1) →
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x = 0 := by
      intro x hx1 hx2
      unfold dual4_f5
      have h0 : ∀ d, d < 5 ^ (m + 1) →
          indI lineF5 (f5Add (m + 1) x d) * indI lineF5 (f5Add (m + 1) x (f5Mul2 (m + 1) d)) *
          fBal (m + 1) lineF5 (f5Add (m + 1) x (f5Mul3 (m + 1) d)) = 0 := by
        intro d hd
        by_cases h1 : f5Add (m + 1) x d < 5
        · have hnot2 : ¬ (f5Add (m + 1) x (f5Mul2 (m + 1) d) < 5) := by
            intro h2
            have he1 := (hf5_lt5_iff_div0 x d).mp h1
            have he2 := (hf5_lt5_iff_div0 x (f5Mul2 (m + 1) d)).mp h2
            have hmul2_div : f5Mul2 (m + 1) d / 5 = f5Mul2 m (d / 5) := hf5_div5 d d
            rw [hmul2_div] at he2
            unfold f5Mul2 at he2
            rw [← f5Add_assoc, he1] at he2
            have hd_lt : d / 5 < 5 ^ m := by
              rw [Nat.pow_succ] at hd
              exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hd
            rw [hf5_zero_left m (d / 5) hd_lt] at he2
            rw [he2] at he1
            have hx_lt : x / 5 < 5 ^ m := by
              rw [Nat.pow_succ] at hx2
              exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx2
            rw [f5Add_zero_right m (x / 5) hx_lt] at he1
            omega
          unfold indI lineF5
          simp [hnot2]
        · unfold indI lineF5
          simp [h1]
      rw [intFinSum_congr (5 ^ (m + 1)) h0, intFinSum_zero]
    -- Exact `L^2` mass `∑_x D(x)^2 = 125 * (N - 5)^2`
    have hL2 : intFinSum (fun x =>
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x *
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x) (5 ^ (m + 1)) =
        125 * (N - 5) * (N - 5) := by
      have hcut := hsum_cut (fun x =>
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x *
        dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x) (5 ^ (m + 1))
        (by omega) (fun x hx1 hx2 => by rw [hdual_ge5 x hx1 hx2]; simp)
      rw [hcut]
      have h5 : ∀ x, x < 5 →
          dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x *
          dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x =
          25 * (N - 5) * (N - 5) := by
        intro x hx
        rw [hdual_lt5 x hx]
        grind
      rw [intFinSum_congr 5 h5, intFinSum_const]
      grind
    have hdiff :
        intFinSum (fun x =>
          dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x *
          dual4_f5 (m + 1) (indI lineF5) (indI lineF5) (fBal (m + 1) lineF5) x) (5 ^ (m + 1)) -
        (a * a * a * a +
          N * (N - 2 * a) * T3_f5 (m + 1) (indI lineF5) (indI lineF5) (indI lineF5)) =
        100 * (N - 5) * (N - 5) := by
      rw [hL2, ha5, hT3]
      grind
    refine ⟨hdiff, ?_⟩
    match m03_p2_offdiagonal_fiber_3ap_extraction (m + 1) (by omega) lineF5 with
    | ⟨h0, hpos0, hlt0, hge0⟩ =>
      refine ⟨h0, hpos0, hlt0, ?_⟩
      change (N - 1) * T3_f5 (m + 1)
          (fun u => indI lineF5 u * indI lineF5 (f5Add (m + 1) u h0))
          (fun v => indI lineF5 v * indI lineF5 (f5Add (m + 1) v (f5Mul2 (m + 1) h0)))
          (fun w => fBal (m + 1) lineF5 w * fBal (m + 1) lineF5 (f5Add (m + 1) w (f5Mul3 (m + 1) h0))) >=
        _ at hge0
      rw [hdiff] at hge0
      have hN_ge25 : (25 : Int) <= N := by
        change (25 : Int) <= ((5 ^ (m + 1) : Nat) : Int)
        omega
      have hNm5_pos : 0 < N - 5 := by omega
      have hprod_pos : 0 < 100 * (N - 5) * (N - 5) := by
        have h1 : 0 < 100 * (N - 5) := Int.mul_pos (by omega) hNm5_pos
        exact Int.mul_pos h1 hNm5_pos
      have hN1_pos : 0 < N - 1 := by omega
      let Tval := T3_f5 (m + 1)
        (fun u => indI lineF5 u * indI lineF5 (f5Add (m + 1) u h0))
        (fun v => indI lineF5 v * indI lineF5 (f5Add (m + 1) v (f5Mul2 (m + 1) h0)))
        (fun w => fBal (m + 1) lineF5 w * fBal (m + 1) lineF5 (f5Add (m + 1) w (f5Mul3 (m + 1) h0)))
      change 0 < Tval
      change (N - 1) * Tval >= 100 * (N - 5) * (N - 5) at hge0
      match Int.le_total Tval 0 with
      | Or.inl hle0 =>
        have hmul_le : (N - 1) * Tval <= 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
        omega
      | Or.inr hge0' =>
        by_cases hz : Tval = 0
        · rw [hz, Int.mul_zero] at hge0
          omega
        · omega

end Erdos142.M03AllPFiberwise3AP
