set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M008: Generalized von Neumann Theorems for 3-AP and 4-AP over `Z / N Z`

- **Original extract:** `GeneralizedVonNeumannCore.lean` (Iteration 1–136 corpus, Module 8)
- **Namespace:** `Erdos142.GeneralizedVonNeumann`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Honest Scope & Verification Boundary
- **Erdős Problem #142 remains OPEN.** This module does not prove any new asymptotic
  bound on `r_k(N)` or resolve Erdős #142.
- **What IS proved here (machine-checked in standalone Zero-Mathlib Lean 4.36.0):**
  1. Finite signed-sum algebra (`intFinSum`), finite bijection invariance, modular shift
     invariance on `Z / N Z`, and coprime modular dilation invariance.
  2. Exact 1D and 2D Cauchy–Schwarz inequalities over `Int`.
  3. Exact unnormalized integer Gowers `U^2` and `U^3` norms (`U2_int`, `U3_int`) and
     3-AP / 4-AP multilinear counts (`T3`, `T4`) on `Z / N Z`.
  4. **3-AP Generalized von Neumann (`gen_von_neumann_3ap`):** for every odd `N > 0`
     (`(2 * inv2) % N = 1`) and all `f0, f1, f2 : Nat → Int`,
     `T3^4 ≤ (L2sq f0)^2 * U2_int f1 * U2_int f2`.
  5. **4-AP Generalized von Neumann (`gen_von_neumann_4ap`):** for every `N > 0` coprime
     to `6` (`(2 * inv2) % N = 1`, `(3 * inv3) % N = 1`) and all `f0, f1, f2, f3 : Nat → Int`,
     `T4^8 ≤ (L2sq f0)^4 * (L2sq f1)^4 * U3_int f2 * U3_int f3`.
- **Audit findings:** Zero mathematical defects were found; all 25 original theorem
  statements are mathematically true and proved verbatim without weakening. Only Lean
  4.36.0 proof-script incompatibilities (tactic rewrites, metavariable unification in
  `intFinSum_congr`, `let`-binding unfolding before `omega`, and modular arithmetic
  rewrites) were repaired.
-/

namespace Erdos142.GeneralizedVonNeumann

/-! ### Part 1: Signed Finite Sums, Bijection Invariance & 1D/2D Cauchy-Schwarz -/

def intFinSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intFinSum f n + f n

theorem intFinSum_congr {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → f i = g i) → intFinSum f n = intFinSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [intFinSum]
    rw [intFinSum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem intFinSum_zero : ∀ n, intFinSum (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [intFinSum, intFinSum_zero n]

theorem intFinSum_add (f g : Nat → Int) :
    ∀ n, intFinSum (fun i => f i + g i) n = intFinSum f n + intFinSum g n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_add f g n]
    omega

theorem intFinSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, intFinSum (fun i => c * f i) n = c * intFinSum f n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_left c f n]
    grind

theorem intFinSum_mul_right (c : Int) (f : Nat → Int) :
    ∀ n, intFinSum (fun i => f i * c) n = intFinSum f n * c
  | 0 => by simp [intFinSum]
  | n + 1 => by
    simp only [intFinSum]
    rw [intFinSum_mul_right c f n]
    grind

theorem intFinSum_swap (F : Nat → Nat → Int) :
    ∀ m n, intFinSum (fun i => intFinSum (fun j => F i j) n) m =
           intFinSum (fun j => intFinSum (fun i => F i j) m) n
  | 0, n => by
    simp only [intFinSum]
    rw [intFinSum_zero]
  | m + 1, n => by
    simp only [intFinSum]
    rw [intFinSum_swap F m n, intFinSum_add (fun j => intFinSum (fun i => F i j) m) (fun j => F m j) n]

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  match Int.le_total 0 x with
  | Or.inl hx => exact Int.mul_nonneg hx hx
  | Or.inr hx =>
    have hnx : 0 <= -x := by omega
    have h1 : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega

theorem intFinSum_nonneg {f : Nat → Int} :
    ∀ n, (∀ i, i < n → 0 <= f i) → 0 <= intFinSum f n
  | 0, _ => by simp [intFinSum]
  | n + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_nonneg n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem intFinSum_indicator (g : Nat → Int) (y0 : Nat) :
    ∀ M, y0 < M → intFinSum (fun y => if y = y0 then g y else 0) M = g y0
  | 0, h => absurd h (Nat.not_lt_zero y0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = y0
    · subst heq
      have hz : intFinSum (fun y => if y = M then g y else 0) M = 0 := by
        calc intFinSum (fun y => if y = M then g y else 0) M
            = intFinSum (fun _ => (0 : Int)) M := intFinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · have hlt : y0 < M := by omega
      simp [heq, intFinSum_indicator g y0 M hlt]

/-- **GENERAL FINITE BIJECTION INVARIANCE FOR SIGNED SUMS**:
    Any pair `(φ, ψ)` mutually inverse on `{0, ..., M - 1}` preserves `intFinSum g M`. -/
theorem intFinSum_bijection_aux (g : Nat → Int) (φ ψ : Nat → Nat) (M : Nat)
    (hφ : ∀ x, x < M → φ x < M ∧ ψ (φ x) = x)
    (hψ : ∀ y, y < M → ψ y < M ∧ φ (ψ y) = y) :
    ∀ k, k <= M →
      intFinSum (fun x => g (φ x)) k =
        intFinSum (fun y => if ψ y < k then g y else 0) M
  | 0, _ => by
    simp only [intFinSum]
    rw [intFinSum_congr (g := fun _ => (0 : Int)) M (fun y _ => by simp), intFinSum_zero]
  | k + 1, hk => by
    simp only [intFinSum]
    rw [intFinSum_bijection_aux g φ ψ M hφ hψ k (Nat.le_of_lt hk)]
    have hk_lt : k < M := hk
    have hphi_k := hφ k hk_lt
    have hsplit : ∀ y, y < M →
        (if ψ y < k + 1 then g y else 0) =
        (if ψ y < k then g y else 0) + (if y = φ k then g y else 0) := by
      intro y hy
      by_cases hlt : ψ y < k
      · have hne : y ≠ φ k := by
          intro heq
          subst heq
          rw [hphi_k.2] at hlt
          omega
        have hlt1 : ψ y < k + 1 := by omega
        simp only [hlt1, hlt, hne, ↓reduceIte, Int.add_zero]
      · by_cases heq_k : ψ y = k
        · have hy_eq : y = φ k := by rw [← heq_k, (hψ y hy).2]
          have hlt1 : ψ y < k + 1 := by omega
          simp only [hlt1, hlt, ↓reduceIte, Int.zero_add]
          simp only [hy_eq, ↓reduceIte]
        · have hne : y ≠ φ k := by
            intro heq
            subst heq
            exact heq_k hphi_k.2
          have hnot1 : ¬ (ψ y < k + 1) := by omega
          simp only [hnot1, hlt, hne, ↓reduceIte, Int.add_zero]
    rw [intFinSum_congr M hsplit, intFinSum_add, intFinSum_indicator g (φ k) M hphi_k.1]

theorem intFinSum_bijection_eq (g : Nat → Int) (φ ψ : Nat → Nat) (M : Nat)
    (hφ : ∀ x, x < M → φ x < M ∧ ψ (φ x) = x)
    (hψ : ∀ y, y < M → ψ y < M ∧ φ (ψ y) = y) :
    intFinSum (fun x => g (φ x)) M = intFinSum g M := by
  rw [intFinSum_bijection_aux g φ ψ M hφ hψ M (Nat.le_refl M)]
  exact intFinSum_congr M (fun y hy => by simp [(hψ y hy).1])

/-- Corollary 1: Modular shift invariance `x ↦ (x + s) % N` on `{0, ..., N - 1}`. -/
theorem intFinSum_mod_shift_eq (g : Nat → Int) (N s : Nat) (hN : 0 < N) :
    intFinSum (fun x => g ((x + s) % N)) N = intFinSum g N := by
  let φ : Nat → Nat := fun x => (x + s) % N
  let ψ : Nat → Nat := fun y => (y + (N - s % N)) % N
  apply intFinSum_bijection_eq g φ ψ N
  · intro x hx
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    have hs : s % N < N := Nat.mod_lt s hN
    rw [Nat.mod_add_mod]
    have h1 : (x + s + (N - s % N)) % N = (x + (s % N + (N - s % N))) % N := by
      have ha : x + s + (N - s % N) = x + (N - s % N) + s := by omega
      have hb : x + (s % N + (N - s % N)) = x + (N - s % N) + s % N := by omega
      rw [ha, hb, Nat.add_mod_mod]
    rw [h1]
    have h2 : s % N + (N - s % N) = N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro y hy
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    have hs : s % N < N := Nat.mod_lt s hN
    rw [Nat.mod_add_mod]
    have h1 : (y + (N - s % N) + s) % N = (y + (N - s % N) + s % N) % N := by
      rw [Nat.add_mod_mod]
    rw [h1]
    have h2 : y + (N - s % N) + s % N = y + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Corollary 2: Coprime dilation invariance `h ↦ (c * h) % N` when `(c * inv_c) % N = 1`. -/
theorem intFinSum_mul_mod_eq (g : Nat → Int) (N c inv_c : Nat) (hN : 0 < N)
    (hinv : (c * inv_c) % N = 1) :
    intFinSum (fun h => g ((c * h) % N)) N = intFinSum g N := by
  let φ : Nat → Nat := fun h => (c * h) % N
  let ψ : Nat → Nat := fun y => (inv_c * y) % N
  apply intFinSum_bijection_eq g φ ψ N
  · intro x hx
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inv_c c,
        Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

/-! ### Part 2: Exact 1D & 2D Cauchy-Schwarz over `Int` -/

theorem lagrange_step (a b : Nat → Int) (an bn : Int) :
    ∀ n, 2 * an * bn * intFinSum (fun i => a i * b i) n <=
         (an * an) * intFinSum (fun i => b i * b i) n +
         (bn * bn) * intFinSum (fun i => a i * a i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := lagrange_step a b an bn n
    simp only [intFinSum]
    have hsq : 0 <= (an * b n - bn * a n) * (an * b n - bn * a n) := int_sq_nonneg _
    have hident :
        (an * an) * (b n * b n) + (bn * bn) * (a n * a n) - 2 * an * bn * (a n * b n) =
        (an * b n - bn * a n) * (an * b n - bn * a n) := by grind
    have hlin :
        2 * an * bn * (intFinSum (fun i => a i * b i) n + a n * b n) =
        2 * an * bn * intFinSum (fun i => a i * b i) n + 2 * an * bn * (a n * b n) := by grind
    have hrhs1 :
        (an * an) * (intFinSum (fun i => b i * b i) n + b n * b n) =
        (an * an) * intFinSum (fun i => b i * b i) n + (an * an) * (b n * b n) := by grind
    have hrhs2 :
        (bn * bn) * (intFinSum (fun i => a i * a i) n + a n * a n) =
        (bn * bn) * intFinSum (fun i => a i * a i) n + (bn * bn) * (a n * a n) := by grind
    omega

theorem intFinSum_cauchy_schwarz (a b : Nat → Int) :
    ∀ n, (intFinSum (fun i => a i * b i) n) * (intFinSum (fun i => a i * b i) n) <=
         intFinSum (fun i => a i * a i) n * intFinSum (fun i => b i * b i) n
  | 0 => by simp [intFinSum]
  | n + 1 => by
    have ih := intFinSum_cauchy_schwarz a b n
    have hlag := lagrange_step a b (a n) (b n) n
    simp only [intFinSum]
    have hl : (intFinSum (fun i => a i * b i) n + a n * b n) *
              (intFinSum (fun i => a i * b i) n + a n * b n) =
              intFinSum (fun i => a i * b i) n * intFinSum (fun i => a i * b i) n +
              2 * a n * b n * intFinSum (fun i => a i * b i) n +
              (a n * a n) * (b n * b n) := by grind
    have hr : (intFinSum (fun i => a i * a i) n + a n * a n) *
              (intFinSum (fun i => b i * b i) n + b n * b n) =
              intFinSum (fun i => a i * a i) n * intFinSum (fun i => b i * b i) n +
              (a n * a n) * intFinSum (fun i => b i * b i) n +
              (b n * b n) * intFinSum (fun i => a i * a i) n +
              (a n * a n) * (b n * b n) := by grind
    rw [hl, hr]
    omega

/-- Exact 2D Cauchy-Schwarz over `{0..m-1} × {0..n-1}` via flat index bijection `idx = i*n + j`! -/
theorem intFinSum_flat_eq (F : Nat → Nat → Int) (n : Nat) (hn : 0 < n) :
    ∀ m, intFinSum (fun idx => F (idx / n) (idx % n)) (m * n) =
         intFinSum (fun i => intFinSum (fun j => F i j) n) m
  | 0 => by simp [intFinSum]
  | m + 1 => by
    have hmul : (m + 1) * n = m * n + n := Nat.succ_mul m n
    rw [hmul]
    have hsplit : ∀ a b (g : Nat → Int), intFinSum g (a + b) = intFinSum g a + intFinSum (fun j => g (a + j)) b := by
      intro a b g
      induction b with
      | zero => simp [intFinSum]
      | succ k ih =>
        have heq : a + (k + 1) = (a + k) + 1 := by omega
        rw [heq]
        simp only [intFinSum]
        rw [ih]
        omega
    rw [hsplit (m * n) n, intFinSum_flat_eq F n hn m]
    simp only [intFinSum]
    have hrow : intFinSum (fun j => F ((m * n + j) / n) ((m * n + j) % n)) n =
                intFinSum (fun j => F m j) n := by
      apply intFinSum_congr n
      intro j hj
      have hdiv : (m * n + j) / n = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right j m hn, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (m * n + j) % n = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]
    rw [hrow]

theorem intFinSum2_cauchy_schwarz (A B : Nat → Nat → Int) (m n : Nat) (hn : 0 < n) :
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) n) m) *
    (intFinSum (fun i => intFinSum (fun j => A i j * B i j) n) m) <=
    intFinSum (fun i => intFinSum (fun j => A i j * A i j) n) m *
    intFinSum (fun i => intFinSum (fun j => B i j * B i j) n) m := by
  rw [← intFinSum_flat_eq (fun i j => A i j * B i j) n hn m,
      ← intFinSum_flat_eq (fun i j => A i j * A i j) n hn m,
      ← intFinSum_flat_eq (fun i j => B i j * B i j) n hn m]
  exact intFinSum_cauchy_schwarz (fun idx => A (idx / n) (idx % n)) (fun idx => B (idx / n) (idx % n)) (m * n)

/-! ### Part 3: Signed L2, Gowers `U^2`, `U^3`, and 3-AP / 4-AP Counts -/

def L2sq (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun x => f x * f x) N

def deriv (N : Nat) (f : Nat → Int) (h x : Nat) : Int :=
  f x * f ((x + h) % N)

def corr (N : Nat) (f : Nat → Int) (h : Nat) : Int :=
  intFinSum (fun x => deriv N f h x) N

def U2_int (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h => corr N f h * corr N f h) N

def U3_int (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h1 => U2_int N (deriv N f h1)) N

def T3 (N : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) N) N

def T4 (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N) N

theorem L2sq_nonneg (N : Nat) (f : Nat → Int) : 0 <= L2sq N f :=
  intFinSum_nonneg N (fun x _ => int_sq_nonneg (f x))

theorem U2_nonneg (N : Nat) (f : Nat → Int) : 0 <= U2_int N f :=
  intFinSum_nonneg N (fun h _ => int_sq_nonneg (corr N f h))

theorem U3_nonneg (N : Nat) (f : Nat → Int) : 0 <= U3_int N f :=
  intFinSum_nonneg N (fun h1 _ => U2_nonneg N (deriv N f h1))

/-- Key Expansion Lemma:
    `∑_x (∑_d g1(x+d) g2(x+2d))^2 = ∑_h corr(g1, h) * corr(g2, (2*h) % N)`. -/
theorem expand_pair_3ap_sq (N : Nat) (g1 g2 : Nat → Int) (hN : 0 < N) :
    intFinSum (fun x =>
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N *
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N) N =
    intFinSum (fun h => corr N g1 h * corr N g2 ((2 * h) % N)) N := by
  have hexp : ∀ x, x < N →
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N *
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) N =
      intFinSum (fun h => intFinSum (fun d =>
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N)) N) N := by
    intro x _
    rw [← intFinSum_mul_right]
    have hinner : ∀ d, d < N →
        (g1 ((x + d) % N) * g2 ((x + 2 * d) % N)) *
        intFinSum (fun d' => g1 ((x + d') % N) * g2 ((x + 2 * d') % N)) N =
        intFinSum (fun h => deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N)) N := by
      intro d _
      rw [← intFinSum_mod_shift_eq (fun d' => g1 ((x + d') % N) * g2 ((x + 2 * d') % N)) N d hN,
          ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h _
      unfold deriv
      have hm1 : (x + (h + d) % N) % N = ((x + d) % N + h) % N := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1
        omega
      have hm2 : (x + 2 * ((h + d) % N)) % N = ((x + 2 * d) % N + (2 * h) % N) % N := by
        have ha : (2 * ((h + d) % N)) % N = (2 * (h + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 2 * (h + d) = (x + 2 * d) + 2 * h := by omega
        rw [heq, Nat.add_mod]
      rw [hm1, hm2]
      grind
    rw [intFinSum_congr N hinner, intFinSum_swap]
  rw [intFinSum_congr N hexp, intFinSum_swap]
  apply intFinSum_congr N
  intro h _
  rw [intFinSum_swap]
  have hshift_x : ∀ d, d < N →
      intFinSum (fun x => deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N)) N =
      intFinSum (fun y => deriv N g1 h y * deriv N g2 ((2 * h) % N) ((y + d) % N)) N := by
    intro d _
    have hcongr : ∀ x, x < N →
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) =
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) (((x + d) % N + d) % N) := by
      intro x _
      have hm : (x + 2 * d) % N = ((x + d) % N + d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hm]
    rw [intFinSum_congr N hcongr]
    exact intFinSum_mod_shift_eq (fun y => deriv N g1 h y * deriv N g2 ((2 * h) % N) ((y + d) % N)) N d hN
  rw [intFinSum_congr N hshift_x, intFinSum_swap]
  have hfactor : ∀ y, y < N →
      intFinSum (fun d => deriv N g1 h y * deriv N g2 ((2 * h) % N) ((y + d) % N)) N =
      deriv N g1 h y * corr N g2 ((2 * h) % N) := by
    intro y _
    rw [intFinSum_mul_left]
    have hcomm : (fun d => deriv N g2 ((2 * h) % N) ((y + d) % N)) =
                 (fun d => deriv N g2 ((2 * h) % N) ((d + y) % N)) := by
      funext d
      rw [Nat.add_comm y d]
    rw [hcomm, intFinSum_mod_shift_eq (deriv N g2 ((2 * h) % N)) N y hN]
    rfl
  rw [intFinSum_congr N hfactor, intFinSum_mul_right]
  rfl

/-- **THEOREM 1 (EXACT 3-AP GENERALIZED VON NEUMANN OVER `Z / N Z`)**:
    For ALL odd `N > 0` (`(2 * inv2) % N = 1`) and ALL signed functions `f0, f1, f2 : Nat → Int`:
      `(T3 N f0 f1 f2)^4 <= (L2sq N f0)^2 * U2_int N f1 * U2_int N f2`. -/
theorem gen_von_neumann_3ap (N inv2 : Nat) (f0 f1 f2 : Nat → Int)
    (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) :
    let t := T3 N f0 f1 f2
    (t * t) * (t * t) <= (L2sq N f0 * L2sq N f0) * U2_int N f1 * U2_int N f2 := by
  dsimp only
  have hstep1 : T3 N f0 f1 f2 * T3 N f0 f1 f2 <=
      L2sq N f0 * intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N := by
    have hrewrite : T3 N f0 f1 f2 =
        intFinSum (fun x => f0 x * intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) N) N := by
      unfold T3
      apply intFinSum_congr N
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro d _
      grind
    rw [hrewrite, ← expand_pair_3ap_sq N f1 f2 hN]
    exact intFinSum_cauchy_schwarz f0 (fun x => intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) N) N
  have hstep2 :
      (intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) *
      (intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) <=
      U2_int N f1 * U2_int N f2 := by
    have hcs := intFinSum_cauchy_schwarz (corr N f1) (fun h => corr N f2 ((2 * h) % N)) N
    have h2u : intFinSum (fun h => corr N f2 ((2 * h) % N) * corr N f2 ((2 * h) % N)) N = U2_int N f2 :=
      intFinSum_mul_mod_eq (fun h => corr N f2 h * corr N f2 h) N 2 inv2 hN hinv2
    rw [h2u] at hcs
    exact hcs
  have hnonneg_l : 0 <= T3 N f0 f1 f2 * T3 N f0 f1 f2 := int_sq_nonneg _
  have hsq1 : (T3 N f0 f1 f2 * T3 N f0 f1 f2) * (T3 N f0 f1 f2 * T3 N f0 f1 f2) <=
      (L2sq N f0 * intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) *
      (L2sq N f0 * intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) :=
    Int.mul_le_mul hstep1 hstep1 hnonneg_l (Int.le_trans hnonneg_l hstep1)
  have hre : (L2sq N f0 * intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) *
             (L2sq N f0 * intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) =
             (L2sq N f0 * L2sq N f0) *
             (intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N *
              intFinSum (fun h => corr N f1 h * corr N f2 ((2 * h) % N)) N) := by grind
  rw [hre] at hsq1
  have hmul2 := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg (L2sq N f0))
  have hassoc : (L2sq N f0 * L2sq N f0) * (U2_int N f1 * U2_int N f2) =
                (L2sq N f0 * L2sq N f0) * U2_int N f1 * U2_int N f2 := by grind
  rw [← hassoc]
  exact Int.le_trans hsq1 hmul2

/-! ### Part 4: Exact 4-AP Generalized von Neumann (U^3 Control) -/

/-- Exact 4-AP first-step expansion:
    `∑_x (∑_d f1(x+d) f2(x+2d) f3(x+3d))^2 = ∑_{h1} ∑_y deriv(f1,h1)(y) * ∑_d deriv(f2,2h1)(y+d) deriv(f3,3h1)(y+2d)`. -/
theorem expand_triple_4ap_sq (N : Nat) (f1 f2 f3 : Nat → Int) (hN : 0 < N) :
    intFinSum (fun x =>
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N *
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N) N =
    intFinSum (fun h1 => intFinSum (fun y =>
      deriv N f1 h1 y *
      intFinSum (fun d => deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                          deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)) N) N) N := by
  have hexp : ∀ x, x < N →
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N *
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N =
      intFinSum (fun h1 => intFinSum (fun d =>
        deriv N f1 h1 ((x + d) % N) *
        deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N)) N) N := by
    intro x _
    rw [← intFinSum_mul_right]
    have hinner : ∀ d, d < N →
        (f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) *
        intFinSum (fun d' => f1 ((x + d') % N) * f2 ((x + 2 * d') % N) * f3 ((x + 3 * d') % N)) N =
        intFinSum (fun h1 =>
          deriv N f1 h1 ((x + d) % N) *
          deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
          deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N)) N := by
      intro d _
      rw [← intFinSum_mod_shift_eq (fun d' => f1 ((x + d') % N) * f2 ((x + 2 * d') % N) * f3 ((x + 3 * d') % N)) N d hN,
          ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h1 _
      unfold deriv
      have hm1 : (x + (h1 + d) % N) % N = ((x + d) % N + h1) % N := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1
        omega
      have hm2 : (x + 2 * ((h1 + d) % N)) % N = ((x + 2 * d) % N + (2 * h1) % N) % N := by
        have ha : (2 * ((h1 + d) % N)) % N = (2 * (h1 + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 2 * (h1 + d) = (x + 2 * d) + 2 * h1 := by omega
        rw [heq, Nat.add_mod]
      have hm3 : (x + 3 * ((h1 + d) % N)) % N = ((x + 3 * d) % N + (3 * h1) % N) % N := by
        have ha : (3 * ((h1 + d) % N)) % N = (3 * (h1 + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 3 * (h1 + d) = (x + 3 * d) + 3 * h1 := by omega
        rw [heq, Nat.add_mod]
      rw [hm1, hm2, hm3]
      grind
    rw [intFinSum_congr N hinner, intFinSum_swap]
  rw [intFinSum_congr N hexp, intFinSum_swap]
  apply intFinSum_congr N
  intro h1 _
  rw [intFinSum_swap]
  have hshift_x : ∀ d, d < N →
      intFinSum (fun x =>
        deriv N f1 h1 ((x + d) % N) *
        deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N)) N =
      intFinSum (fun y =>
        deriv N f1 h1 y *
        (deriv N f2 ((2 * h1) % N) ((y + d) % N) *
         deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N))) N := by
    intro d _
    have hcongr : ∀ x, x < N →
        deriv N f1 h1 ((x + d) % N) *
        deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N) =
        deriv N f1 h1 ((x + d) % N) *
        (deriv N f2 ((2 * h1) % N) (((x + d) % N + d) % N) *
         deriv N f3 ((3 * h1) % N) (((x + d) % N + 2 * d) % N)) := by
      intro x _
      have hm2 : (x + 2 * d) % N = ((x + d) % N + d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      have hm3 : (x + 3 * d) % N = ((x + d) % N + 2 * d) % N := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hm2, hm3]
      grind
    rw [intFinSum_congr N hcongr]
    exact intFinSum_mod_shift_eq
      (fun y => deriv N f1 h1 y * (deriv N f2 ((2 * h1) % N) ((y + d) % N) * deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)))
      N d hN
  rw [intFinSum_congr N hshift_x, intFinSum_swap]
  apply intFinSum_congr N
  intro y _
  rw [intFinSum_mul_left]

/-- Exact derivative-energy identity: `∑_{h1} ∑_y deriv(f1, h1)(y)^2 = (L2sq N f1)^2`. -/
theorem sum_deriv_sq_eq_L2sq_sq (N : Nat) (f : Nat → Int) (hN : 0 < N) :
    intFinSum (fun h1 => intFinSum (fun y => deriv N f h1 y * deriv N f h1 y) N) N =
      L2sq N f * L2sq N f := by
  rw [intFinSum_swap]
  have hinner : ∀ y, y < N →
      intFinSum (fun h1 => deriv N f h1 y * deriv N f h1 y) N =
      (f y * f y) * L2sq N f := by
    intro y _
    have h1 : ∀ h1, h1 < N →
        deriv N f h1 y * deriv N f h1 y = (f y * f y) * (f ((h1 + y) % N) * f ((h1 + y) % N)) := by
      intro h1 _
      unfold deriv
      rw [Nat.add_comm y h1]
      grind
    rw [intFinSum_congr N h1, intFinSum_mul_left,
        intFinSum_mod_shift_eq (fun z => f z * f z) N y hN]
    rfl
  rw [intFinSum_congr N hinner, intFinSum_mul_right]
  rfl

/-- **THEOREM 2 (EXACT 4-AP GENERALIZED VON NEUMANN OVER `Z / N Z`)**:
    For ALL `N > 0` coprime to 6 (`(2 * inv2) % N = 1`, `(3 * inv3) % N = 1`) and ALL signed
    functions `f0, f1, f2, f3 : Nat → Int`:
      `T4^8 <= (L2sq N f0)^4 * (L2sq N f1)^4 * U3_int N f2 * U3_int N f3`. -/
theorem gen_von_neumann_4ap (N inv2 inv3 : Nat) (f0 f1 f2 f3 : Nat → Int)
    (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) (hinv3 : (3 * inv3) % N = 1) :
    let t := T4 N f0 f1 f2 f3
    let t4 := (t * t) * (t * t)
    let a4 := (L2sq N f0 * L2sq N f0) * (L2sq N f0 * L2sq N f0)
    let b4 := (L2sq N f1 * L2sq N f1) * (L2sq N f1 * L2sq N f1)
    t4 * t4 <= a4 * b4 * U3_int N f2 * U3_int N f3 := by
  dsimp only
  let S1 := intFinSum (fun h1 => intFinSum (fun y =>
              deriv N f1 h1 y *
              intFinSum (fun d => deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                                  deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)) N) N) N
  let S2 := intFinSum (fun h1 => intFinSum (fun h2 =>
              corr N (deriv N f2 ((2 * h1) % N)) h2 *
              corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) N) N
  have hstep1 : T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3 <= L2sq N f0 * S1 := by
    have hrew : T4 N f0 f1 f2 f3 =
        intFinSum (fun x => f0 x * intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N) N := by
      unfold T4
      apply intFinSum_congr N
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro d _
      grind
    rw [hrew]
    have hcs := intFinSum_cauchy_schwarz f0
      (fun x => intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) N) N
    rw [expand_triple_4ap_sq N f1 f2 f3 hN] at hcs
    exact hcs
  have hstep2 : S1 * S1 <= (L2sq N f1 * L2sq N f1) * S2 := by
    have hcs := intFinSum2_cauchy_schwarz
      (fun h1 y => deriv N f1 h1 y)
      (fun h1 y => intFinSum (fun d => deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                                       deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)) N)
      N N hN
    rw [sum_deriv_sq_eq_L2sq_sq N f1 hN] at hcs
    have hright :
        intFinSum (fun h1 => intFinSum (fun y =>
          intFinSum (fun d => deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                              deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)) N *
          intFinSum (fun d => deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                              deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N)) N) N) N = S2 := by
      apply intFinSum_congr N
      intro h1 _
      exact expand_pair_3ap_sq N (deriv N f2 ((2 * h1) % N)) (deriv N f3 ((3 * h1) % N)) hN
    rw [hright] at hcs
    exact hcs
  have hstep3 : S2 * S2 <= U3_int N f2 * U3_int N f3 := by
    have hcs := intFinSum2_cauchy_schwarz
      (fun h1 h2 => corr N (deriv N f2 ((2 * h1) % N)) h2)
      (fun h1 h2 => corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N))
      N N hN
    have hu2 : intFinSum (fun h1 => intFinSum (fun h2 =>
                  corr N (deriv N f2 ((2 * h1) % N)) h2 *
                  corr N (deriv N f2 ((2 * h1) % N)) h2) N) N = U3_int N f2 := by
      exact intFinSum_mul_mod_eq (fun h1 => U2_int N (deriv N f2 h1)) N 2 inv2 hN hinv2
    have hu3 : intFinSum (fun h1 => intFinSum (fun h2 =>
                  corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) *
                  corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) N) N = U3_int N f3 := by
      have hinner : ∀ h1, h1 < N →
          intFinSum (fun h2 =>
            corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) *
            corr N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) N =
          U2_int N (deriv N f3 ((3 * h1) % N)) := by
        intro h1 _
        exact intFinSum_mul_mod_eq (fun h2 => corr N (deriv N f3 ((3 * h1) % N)) h2 *
                                              corr N (deriv N f3 ((3 * h1) % N)) h2) N 2 inv2 hN hinv2
      rw [intFinSum_congr N hinner]
      exact intFinSum_mul_mod_eq (fun h1 => U2_int N (deriv N f3 h1)) N 3 inv3 hN hinv3
    rw [hu2, hu3] at hcs
    exact hcs
  have hnn0 : 0 <= T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3 := int_sq_nonneg _
  have h1sq : (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) * (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) <=
      (L2sq N f0 * L2sq N f0) * (S1 * S1) := by
    have hm := Int.mul_le_mul hstep1 hstep1 hnn0 (Int.le_trans hnn0 hstep1)
    have hre : (L2sq N f0 * S1) * (L2sq N f0 * S1) = (L2sq N f0 * L2sq N f0) * (S1 * S1) := by grind
    rw [hre] at hm
    exact hm
  have h12 : (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) * (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) <=
      ((L2sq N f0 * L2sq N f0) * (L2sq N f1 * L2sq N f1)) * S2 := by
    have hm := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg (L2sq N f0))
    have hre : (L2sq N f0 * L2sq N f0) * ((L2sq N f1 * L2sq N f1) * S2) =
               ((L2sq N f0 * L2sq N f0) * (L2sq N f1 * L2sq N f1)) * S2 := by grind
    rw [hre] at hm
    exact Int.le_trans h1sq hm
  have hnn4 : 0 <= (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) * (T4 N f0 f1 f2 f3 * T4 N f0 f1 f2 f3) :=
    int_sq_nonneg _
  have h12sq := Int.mul_le_mul h12 h12 hnn4 (Int.le_trans hnn4 h12)
  have hre2 :
      (((L2sq N f0 * L2sq N f0) * (L2sq N f1 * L2sq N f1)) * S2) *
      (((L2sq N f0 * L2sq N f0) * (L2sq N f1 * L2sq N f1)) * S2) =
      (((L2sq N f0 * L2sq N f0) * (L2sq N f0 * L2sq N f0)) *
       ((L2sq N f1 * L2sq N f1) * (L2sq N f1 * L2sq N f1))) * (S2 * S2) := by grind
  rw [hre2] at h12sq
  have hnn_ab : 0 <= ((L2sq N f0 * L2sq N f0) * (L2sq N f0 * L2sq N f0)) *
                     ((L2sq N f1 * L2sq N f1) * (L2sq N f1 * L2sq N f1)) :=
    Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have hfin := Int.mul_le_mul_of_nonneg_left hstep3 hnn_ab
  have hassoc :
      (((L2sq N f0 * L2sq N f0) * (L2sq N f0 * L2sq N f0)) *
       ((L2sq N f1 * L2sq N f1) * (L2sq N f1 * L2sq N f1))) * (U3_int N f2 * U3_int N f3) =
      ((L2sq N f0 * L2sq N f0) * (L2sq N f0 * L2sq N f0)) *
      ((L2sq N f1 * L2sq N f1) * (L2sq N f1 * L2sq N f1)) * U3_int N f2 * U3_int N f3 := by grind
  rw [← hassoc]
  exact Int.le_trans h12sq hfin

end Erdos142.GeneralizedVonNeumann
