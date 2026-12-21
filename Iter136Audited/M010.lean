set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M010: Exact Sharp 5-AP Generalized von Neumann Theorem (`U^4` Control) over `Z / N Z`

- **Original extract:** `Gowers5AP_U4_VonNeumann.lean` (Iteration 1–136 corpus, Module 10)
- **Namespace:** `Erdos142.Gowers5AP`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
- **Audit verdict:** `VERIFIED_ORIGINAL_STATEMENTS`
- **Epistemic class:** `E_FormalizedKnown`

## Honest Scope & Verification Boundary
- **Erdős Problem #142 remains OPEN.** This module does not prove any new asymptotic
  bound on `r_k(N)` or resolve Erdős #142.
- **What IS proved here (machine-checked in standalone Zero-Mathlib Lean 4.36.0 Core):**
  1. Finite signed-sum algebra (`intFinSum`), finite bijection invariance, modular shift
     invariance on `Z / N Z`, coprime modular dilation invariance, and automatic inversion
     of `4` modulo `N` from an inverse of `2` modulo `N` (`inv4_of_inv2`).
  2. Exact 1D, 2D, and 3D Cauchy–Schwarz inequalities over `Int`
     (`intFinSum_cauchy_schwarz`, `intFinSum2_cauchy_schwarz`, `intFinSum3_cauchy_schwarz`).
  3. Exact unnormalized integer Gowers `U^2`, `U^3`, `U^4` norms (`U2_int`, `U3_int`,
     `U4_int`), the 5-AP multilinear form `T5` on `Z / N Z`, the 3-AP/4-AP/5-AP squared
     derivative-expansion identities (`expand_pair_3ap_sq`, `expand_triple_4ap_sq`,
     `expand_quad_5ap_sq`), and the first- and second-order derivative square-sum
     identities (`sum_deriv_sq_eq_L2sq_sq`, `sum_deriv2_sq_eq_U2_sq`).
  4. **Exact Sharp 5-AP Generalized von Neumann (`gen_von_neumann_5ap`):** for every
     `N > 0` coprime to `6` (`(2 * inv2) % N = 1`, `(3 * inv3) % N = 1`) and all signed
     functions `f0, f1, f2, f3, f4 : Nat → Int`,
     `T5^16 <= (L2sq f0)^8 * (L2sq f1)^8 * (U2_int (f2^2))^2 * U4_int f3 * U4_int f4`.
- **Audit findings:** Zero mathematical defects were found; all 24 original theorem
  statements are mathematically true, homogeneous, sharp (attaining equality on constant
  functions), and proved verbatim without weakening. Only Lean 4.36.0 proof-script
  incompatibilities (`intFinSum_swap` zero case, `intFinSum_congr` target instantiation,
  single-line `by omega; simp` parsing, `Nat.add_mod`/`Nat.mod_mod` rewrites, nonlinear
  `Nat` product in `inv4_of_inv2`, `let`-binding unfolding before `omega` in 1D
  Cauchy–Schwarz, and folding `U2_int` in `hu3`) were repaired.
-/

namespace Erdos142.Gowers5AP

/-! ### Part 1: Signed Finite Sums, Bijection Invariance & 1D/2D/3D Cauchy-Schwarz -/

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

theorem intFinSum_indicator (g : Nat → Int) (y0 : Nat) :
    ∀ M, y0 < M → intFinSum (fun y => if y = y0 then g y else 0) M = g y0
  | 0, h => absurd h (Nat.not_lt_zero y0)
  | M + 1, h => by
    simp only [intFinSum]
    by_cases heq : M = y0
    · subst heq
      have hz : intFinSum (fun y => if y = M then g y else 0) M = 0 := by
        calc intFinSum (fun y => if y = M then g y else 0) M
            = intFinSum (fun _ => (0 : Int)) M :=
              intFinSum_congr M (fun y hy => by
                have hne : y ≠ M := by omega
                simp [hne])
          _ = 0 := intFinSum_zero M
      simp [hz]
    · have hlt : y0 < M := by omega
      simp [heq, intFinSum_indicator g y0 M hlt]

theorem intFinSum_bijection_aux (g : Nat → Int) (φ ψ : Nat → Nat) (M : Nat)
    (hφ : ∀ x, x < M → φ x < M ∧ ψ (φ x) = x)
    (hψ : ∀ y, y < M → ψ y < M ∧ φ (ψ y) = y) :
    ∀ k, k <= M →
      intFinSum (fun x => g (φ x)) k =
        intFinSum (fun y => if ψ y < k then g y else 0) M
  | 0, _ => by
    simp only [intFinSum]
    calc (0 : Int)
        = intFinSum (fun _ => (0 : Int)) M := (intFinSum_zero M).symm
      _ = intFinSum (fun y => if ψ y < 0 then g y else 0) M :=
          intFinSum_congr M (fun y _ => by simp)
  | k + 1, hk => by
    simp only [intFinSum]
    rw [intFinSum_bijection_aux g φ ψ M hφ hψ k (Nat.le_of_lt hk)]
    have hphi_k := hφ k hk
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
        simp [hlt, hlt1, hne]
      · by_cases heq_k : ψ y = k
        · have hy_eq : y = φ k := by rw [← heq_k, (hψ y hy).2]
          have hlt1 : ψ y < k + 1 := by omega
          simp [hlt, hlt1]
          simp [hy_eq]
        · have hne : y ≠ φ k := by
            intro heq
            subst heq
            exact heq_k hphi_k.2
          have hnot1 : ¬ (ψ y < k + 1) := by omega
          simp [hlt, hnot1, hne]
    rw [intFinSum_congr M hsplit, intFinSum_add, intFinSum_indicator g (φ k) M hphi_k.1]

theorem intFinSum_bijection_eq (g : Nat → Int) (φ ψ : Nat → Nat) (M : Nat)
    (hφ : ∀ x, x < M → φ x < M ∧ ψ (φ x) = x)
    (hψ : ∀ y, y < M → ψ y < M ∧ φ (ψ y) = y) :
    intFinSum (fun x => g (φ x)) M = intFinSum g M := by
  rw [intFinSum_bijection_aux g φ ψ M hφ hψ M (Nat.le_refl M)]
  exact intFinSum_congr M (fun y hy => by simp [(hψ y hy).1])

theorem intFinSum_mod_shift_eq (g : Nat → Int) (N s : Nat) (hN : 0 < N) :
    intFinSum (fun x => g ((x + s) % N)) N = intFinSum g N := by
  let φ : Nat → Nat := fun x => (x + s) % N
  let ψ : Nat → Nat := fun y => (y + (N - s % N)) % N
  apply intFinSum_bijection_eq g φ ψ N
  · intro x hx
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    have hs : s % N < N := Nat.mod_lt s hN
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : (x + s + (N - s % N)) % N = (x + (s % N + (N - s % N))) % N := by
      have ha : x + s + (N - s % N) = x + (N - s % N) + s := by omega
      have hb : x + (s % N + (N - s % N)) = x + (N - s % N) + s % N := by omega
      rw [ha, hb, Nat.add_mod (x + (N - s % N)) s, Nat.add_mod (x + (N - s % N)) (s % N), Nat.mod_mod]
    rw [h1]
    have h2 : s % N + (N - s % N) = N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro y hy
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    simp only [φ, ψ]
    have hs : s % N < N := Nat.mod_lt s hN
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : (y + (N - s % N) + s) % N = (y + (N - s % N) + s % N) % N := by
      rw [Nat.add_mod (y + (N - s % N)) s, Nat.add_mod (y + (N - s % N)) (s % N), Nat.mod_mod]
    rw [h1]
    have h2 : y + (N - s % N) + s % N = y + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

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

/-- Automatic inverse of 4 mod N from inverse of 2 mod N: `(4 * (inv2 * inv2)) % N = 1`. -/
theorem inv4_of_inv2 (N inv2 : Nat) (hinv2 : (2 * inv2) % N = 1) :
    (4 * (inv2 * inv2)) % N = 1 := by
  have h1 : 4 * (inv2 * inv2) = (2 * inv2) * (2 * inv2) := by grind
  rw [h1, Nat.mul_mod, hinv2, Nat.one_mul]
  have h1mod : 1 % N = (2 * inv2) % N % N := by rw [hinv2]
  rw [Nat.mod_mod] at h1mod
  rw [h1mod]
  exact hinv2

/-! ### Part 2: Exact 1D, 2D & 3D Cauchy-Schwarz over `Int` -/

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
    let S := intFinSum (fun i => a i * b i) n
    let A := intFinSum (fun i => a i * a i) n
    let B := intFinSum (fun i => b i * b i) n
    have hl : (S + a n * b n) * (S + a n * b n) =
              S * S + 2 * a n * b n * S + (a n * a n) * (b n * b n) := by grind
    have hr : (A + a n * a n) * (B + b n * b n) =
              A * B + (a n * a n) * B + (b n * b n) * A + (a n * a n) * (b n * b n) := by grind
    change (S + a n * b n) * (S + a n * b n) <= (A + a n * a n) * (B + b n * b n)
    change S * S <= A * B at ih
    change 2 * a n * b n * S <= (a n * a n) * B + (b n * b n) * A at hlag
    omega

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

/-- Exact 3D Cauchy-Schwarz over `{0..m-1} × {0..n-1} × {0..p-1}`! -/
theorem intFinSum3_cauchy_schwarz (A B : Nat → Nat → Nat → Int) (m n p : Nat) (hn : 0 < n) (hp : 0 < p) :
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => A i j k * B i j k) p) n) m) *
    (intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => A i j k * B i j k) p) n) m) <=
    intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => A i j k * A i j k) p) n) m *
    intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => B i j k * B i j k) p) n) m := by
  have hnp : 0 < n * p := Nat.mul_pos hn hp
  have hfl : ∀ (G : Nat → Nat → Nat → Int),
      intFinSum (fun i => intFinSum (fun j => intFinSum (fun k => G i j k) p) n) m =
      intFinSum (fun i => intFinSum (fun idx => G i (idx / p) (idx % p)) (n * p)) m := by
    intro G
    apply intFinSum_congr m
    intro i _
    exact (intFinSum_flat_eq (fun j k => G i j k) p hp n).symm
  rw [hfl (fun i j k => A i j k * B i j k),
      hfl (fun i j k => A i j k * A i j k),
      hfl (fun i j k => B i j k * B i j k)]
  exact intFinSum2_cauchy_schwarz
    (fun i idx => A i (idx / p) (idx % p))
    (fun i idx => B i (idx / p) (idx % p))
    m (n * p) hnp

/-! ### Part 3: Gowers `U^2`, `U^3`, `U^4` Norms & Exact Expansion Identities -/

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

def U4_int (N : Nat) (f : Nat → Int) : Int :=
  intFinSum (fun h1 => U3_int N (deriv N f h1)) N

def T5 (N : Nat) (f0 f1 f2 f3 f4 : Nat → Int) : Int :=
  intFinSum (fun x => intFinSum (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) *
    f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N) N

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
        rw [Nat.add_mod x ((h + d) % N), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((x + d) % N) h, Nat.mod_mod, ← Nat.add_mod]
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
    have hc : ∀ x, x < N →
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) =
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) (((x + d) % N + d) % N) := by
      intro x _
      have hm : (x + 2 * d) % N = ((x + d) % N + d) % N := by
        rw [Nat.add_mod ((x + d) % N) d, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      rw [hm]
    rw [intFinSum_congr N hc]
    exact intFinSum_mod_shift_eq (fun y => deriv N g1 h y * deriv N g2 ((2 * h) % N) ((y + d) % N)) N d hN
  rw [intFinSum_congr N hshift_x, intFinSum_swap]
  have hfac : ∀ y, y < N →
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
  rw [intFinSum_congr N hfac, intFinSum_mul_right]
  rfl

theorem expand_triple_4ap_sq (N : Nat) (g1 g2 g3 : Nat → Int) (hN : 0 < N) :
    intFinSum (fun x =>
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N) * g3 ((x + 3 * d) % N)) N *
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N) * g3 ((x + 3 * d) % N)) N) N =
    intFinSum (fun h => intFinSum (fun y =>
      deriv N g1 h y *
      intFinSum (fun d => deriv N g2 ((2 * h) % N) ((y + d) % N) *
                          deriv N g3 ((3 * h) % N) ((y + 2 * d) % N)) N) N) N := by
  have hexp : ∀ x, x < N →
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N) * g3 ((x + 3 * d) % N)) N *
      intFinSum (fun d => g1 ((x + d) % N) * g2 ((x + 2 * d) % N) * g3 ((x + 3 * d) % N)) N =
      intFinSum (fun h => intFinSum (fun d =>
        deriv N g1 h ((x + d) % N) *
        deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) *
        deriv N g3 ((3 * h) % N) ((x + 3 * d) % N)) N) N := by
    intro x _
    rw [← intFinSum_mul_right]
    have hinner : ∀ d, d < N →
        (g1 ((x + d) % N) * g2 ((x + 2 * d) % N) * g3 ((x + 3 * d) % N)) *
        intFinSum (fun d' => g1 ((x + d') % N) * g2 ((x + 2 * d') % N) * g3 ((x + 3 * d') % N)) N =
        intFinSum (fun h =>
          deriv N g1 h ((x + d) % N) *
          deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) *
          deriv N g3 ((3 * h) % N) ((x + 3 * d) % N)) N := by
      intro d _
      rw [← intFinSum_mod_shift_eq (fun d' => g1 ((x + d') % N) * g2 ((x + 2 * d') % N) * g3 ((x + 3 * d') % N)) N d hN,
          ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h _
      unfold deriv
      have hm1 : (x + (h + d) % N) % N = ((x + d) % N + h) % N := by
        rw [Nat.add_mod x ((h + d) % N), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((x + d) % N) h, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      have hm2 : (x + 2 * ((h + d) % N)) % N = ((x + 2 * d) % N + (2 * h) % N) % N := by
        have ha : (2 * ((h + d) % N)) % N = (2 * (h + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 2 * (h + d) = (x + 2 * d) + 2 * h := by omega
        rw [heq, Nat.add_mod]
      have hm3 : (x + 3 * ((h + d) % N)) % N = ((x + 3 * d) % N + (3 * h) % N) % N := by
        have ha : (3 * ((h + d) % N)) % N = (3 * (h + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 3 * (h + d) = (x + 3 * d) + 3 * h := by omega
        rw [heq, Nat.add_mod]
      rw [hm1, hm2, hm3]
      grind
    rw [intFinSum_congr N hinner, intFinSum_swap]
  rw [intFinSum_congr N hexp, intFinSum_swap]
  apply intFinSum_congr N
  intro h _
  rw [intFinSum_swap]
  have hshift_x : ∀ d, d < N →
      intFinSum (fun x => deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) *
                          deriv N g3 ((3 * h) % N) ((x + 3 * d) % N)) N =
      intFinSum (fun y => deriv N g1 h y *
                          (deriv N g2 ((2 * h) % N) ((y + d) % N) * deriv N g3 ((3 * h) % N) ((y + 2 * d) % N))) N := by
    intro d _
    have hc : ∀ x, x < N →
        deriv N g1 h ((x + d) % N) * deriv N g2 ((2 * h) % N) ((x + 2 * d) % N) *
        deriv N g3 ((3 * h) % N) ((x + 3 * d) % N) =
        deriv N g1 h ((x + d) % N) *
        (deriv N g2 ((2 * h) % N) (((x + d) % N + d) % N) *
         deriv N g3 ((3 * h) % N) (((x + d) % N + 2 * d) % N)) := by
      intro x _
      have hm2 : (x + 2 * d) % N = ((x + d) % N + d) % N := by
        rw [Nat.add_mod ((x + d) % N) d, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      have hm3 : (x + 3 * d) % N = ((x + d) % N + 2 * d) % N := by
        rw [Nat.add_mod ((x + d) % N) (2 * d), Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      rw [hm2, hm3]
      grind
    rw [intFinSum_congr N hc]
    exact intFinSum_mod_shift_eq
      (fun y => deriv N g1 h y * (deriv N g2 ((2 * h) % N) ((y + d) % N) * deriv N g3 ((3 * h) % N) ((y + 2 * d) % N)))
      N d hN
  rw [intFinSum_congr N hshift_x, intFinSum_swap]
  apply intFinSum_congr N
  intro y _
  rw [intFinSum_mul_left]

/-- Exact 5-AP first-step expansion:
    `∑_x (∑_d f1(x+d) f2(x+2d) f3(x+3d) f4(x+4d))^2 = ∑_{h1,y} deriv(f1,h1)(y) * ∑_d deriv(f2,2h1)(y+d) deriv(f3,3h1)(y+2d) deriv(f4,4h1)(y+3d)`. -/
theorem expand_quad_5ap_sq (N : Nat) (f1 f2 f3 f4 : Nat → Int) (hN : 0 < N) :
    intFinSum (fun x =>
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N *
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N) N =
    intFinSum (fun h1 => intFinSum (fun y =>
      deriv N f1 h1 y *
      intFinSum (fun d =>
        deriv N f2 ((2 * h1) % N) ((y + d) % N) *
        deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
        deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)) N) N) N := by
  have hexp : ∀ x, x < N →
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N *
      intFinSum (fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N =
      intFinSum (fun h1 => intFinSum (fun d =>
        deriv N f1 h1 ((x + d) % N) *
        deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N) *
        deriv N f4 ((4 * h1) % N) ((x + 4 * d) % N)) N) N := by
    intro x _
    rw [← intFinSum_mul_right]
    have hinner : ∀ d, d < N →
        (f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) *
        intFinSum (fun d' => f1 ((x + d') % N) * f2 ((x + 2 * d') % N) * f3 ((x + 3 * d') % N) * f4 ((x + 4 * d') % N)) N =
        intFinSum (fun h1 =>
          deriv N f1 h1 ((x + d) % N) *
          deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
          deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N) *
          deriv N f4 ((4 * h1) % N) ((x + 4 * d) % N)) N := by
      intro d _
      rw [← intFinSum_mod_shift_eq
            (fun d' => f1 ((x + d') % N) * f2 ((x + 2 * d') % N) * f3 ((x + 3 * d') % N) * f4 ((x + 4 * d') % N))
            N d hN,
          ← intFinSum_mul_left]
      apply intFinSum_congr N
      intro h1 _
      unfold deriv
      have hm1 : (x + (h1 + d) % N) % N = ((x + d) % N + h1) % N := by
        rw [Nat.add_mod x ((h1 + d) % N), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((x + d) % N) h1, Nat.mod_mod, ← Nat.add_mod]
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
      have hm4 : (x + 4 * ((h1 + d) % N)) % N = ((x + 4 * d) % N + (4 * h1) % N) % N := by
        have ha : (4 * ((h1 + d) % N)) % N = (4 * (h1 + d)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, ha, ← Nat.add_mod]
        have heq : x + 4 * (h1 + d) = (x + 4 * d) + 4 * h1 := by omega
        rw [heq, Nat.add_mod]
      rw [hm1, hm2, hm3, hm4]
      grind
    rw [intFinSum_congr N hinner, intFinSum_swap]
  rw [intFinSum_congr N hexp, intFinSum_swap]
  apply intFinSum_congr N
  intro h1 _
  rw [intFinSum_swap]
  have hshift_x : ∀ d, d < N →
      intFinSum (fun x =>
        deriv N f1 h1 ((x + d) % N) * deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N) * deriv N f4 ((4 * h1) % N) ((x + 4 * d) % N)) N =
      intFinSum (fun y =>
        deriv N f1 h1 y *
        (deriv N f2 ((2 * h1) % N) ((y + d) % N) *
         deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
         deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N))) N := by
    intro d _
    have hc : ∀ x, x < N →
        deriv N f1 h1 ((x + d) % N) * deriv N f2 ((2 * h1) % N) ((x + 2 * d) % N) *
        deriv N f3 ((3 * h1) % N) ((x + 3 * d) % N) * deriv N f4 ((4 * h1) % N) ((x + 4 * d) % N) =
        deriv N f1 h1 ((x + d) % N) *
        (deriv N f2 ((2 * h1) % N) (((x + d) % N + d) % N) *
         deriv N f3 ((3 * h1) % N) (((x + d) % N + 2 * d) % N) *
         deriv N f4 ((4 * h1) % N) (((x + d) % N + 3 * d) % N)) := by
      intro x _
      have hm2 : (x + 2 * d) % N = ((x + d) % N + d) % N := by
        rw [Nat.add_mod ((x + d) % N) d, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      have hm3 : (x + 3 * d) % N = ((x + d) % N + 2 * d) % N := by
        rw [Nat.add_mod ((x + d) % N) (2 * d), Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      have hm4 : (x + 4 * d) % N = ((x + d) % N + 3 * d) % N := by
        rw [Nat.add_mod ((x + d) % N) (3 * d), Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      rw [hm2, hm3, hm4]
      grind
    rw [intFinSum_congr N hc]
    exact intFinSum_mod_shift_eq
      (fun y => deriv N f1 h1 y *
                (deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                 deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
                 deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)))
      N d hN
  rw [intFinSum_congr N hshift_x, intFinSum_swap]
  apply intFinSum_congr N
  intro y _
  rw [intFinSum_mul_left]

theorem sum_deriv_sq_eq_L2sq_sq (N : Nat) (f : Nat → Int) (hN : 0 < N) :
    intFinSum (fun h1 => intFinSum (fun y => deriv N f h1 y * deriv N f h1 y) N) N =
      L2sq N f * L2sq N f := by
  rw [intFinSum_swap]
  have hinner : ∀ y, y < N →
      intFinSum (fun h1 => deriv N f h1 y * deriv N f h1 y) N = (f y * f y) * L2sq N f := by
    intro y _
    have h1 : ∀ h1, h1 < N →
        deriv N f h1 y * deriv N f h1 y = (f y * f y) * (f ((h1 + y) % N) * f ((h1 + y) % N)) := by
      intro h1 _
      unfold deriv
      rw [Nat.add_comm y h1]
      grind
    rw [intFinSum_congr N h1, intFinSum_mul_left, intFinSum_mod_shift_eq (fun z => f z * f z) N y hN]
    rfl
  rw [intFinSum_congr N hinner, intFinSum_mul_right]
  rfl

/-- Exact 2nd-order derivative square-sum identity:
    `∑_{h1} ∑_{h2} ∑_z (deriv (deriv f (2*h1)) h2 z)^2 = U2_int N (fun x => f x * f x)`. -/
theorem sum_deriv2_sq_eq_U2_sq (N inv2 : Nat) (f : Nat → Int) (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) :
    intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun z =>
      deriv N (deriv N f ((2 * h1) % N)) h2 z * deriv N (deriv N f ((2 * h1) % N)) h2 z) N) N) N =
    U2_int N (fun x => f x * f x) := by
  -- Step 1: Remove dilation 2*h1 via inv2!
  have hdil := intFinSum_mul_mod_eq
    (fun h1 => intFinSum (fun h2 => intFinSum (fun z =>
      deriv N (deriv N f h1) h2 z * deriv N (deriv N f h1) h2 z) N) N)
    N 2 inv2 hN hinv2
  rw [hdil]
  -- Step 2: For each fixed h1, ∑_{h2} ∑_z (deriv g h2 z)^2 = (∑_z g(z)^2)^2 where g = deriv f h1!
  -- And ∑_z (deriv f h1 z)^2 = corr N (fun x => f x * f x) h1!
  unfold U2_int
  apply intFinSum_congr N
  intro h1 _
  rw [sum_deriv_sq_eq_L2sq_sq N (deriv N f h1) hN]
  have hcorr : L2sq N (deriv N f h1) = corr N (fun x => f x * f x) h1 := by
    unfold L2sq corr deriv
    apply intFinSum_congr N
    intro x _
    grind
  rw [hcorr]

/-! ### Part 4: Main Theorem — Exact Sharp 5-AP Generalized von Neumann (U^4 Control) -/

/-- **EXACT SHARP 5-AP GENERALIZED VON NEUMANN THEOREM ON `Z / N Z` (M04 U^4 CONTROL)**:
    For ALL `N > 0` coprime to 6 (`(2 * inv2) % N = 1`, `(3 * inv3) % N = 1`) and ALL signed
    functions `f0, f1, f2, f3, f4 : Nat → Int`:
      `T5^16 <= (L2sq f0)^8 * (L2sq f1)^8 * (U2_int (f2^2))^2 * U4_int f3 * U4_int f4`. -/
theorem gen_von_neumann_5ap (N inv2 inv3 : Nat) (f0 f1 f2 f3 f4 : Nat → Int)
    (hN : 0 < N) (hinv2 : (2 * inv2) % N = 1) (hinv3 : (3 * inv3) % N = 1) :
    let t  := T5 N f0 f1 f2 f3 f4
    let t2 := t * t
    let t4 := t2 * t2
    let t8 := t4 * t4
    let a2 := L2sq N f0 * L2sq N f0; let a4 := a2 * a2; let a8 := a4 * a4
    let b2 := L2sq N f1 * L2sq N f1; let b4 := b2 * b2; let b8 := b4 * b4
    let c2 := U2_int N (fun x => f2 x * f2 x) * U2_int N (fun x => f2 x * f2 x)
    t8 * t8 <= a8 * b8 * c2 * U4_int N f3 * U4_int N f4 := by
  dsimp only
  let S1 := intFinSum (fun h1 => intFinSum (fun y =>
              deriv N f1 h1 y *
              intFinSum (fun d =>
                deriv N f2 ((2 * h1) % N) ((y + d) % N) *
                deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
                deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)) N) N) N
  let S2 := intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun z =>
              deriv N (deriv N f2 ((2 * h1) % N)) h2 z *
              intFinSum (fun d =>
                deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) ((z + d) % N) *
                deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N) ((z + 2 * d) % N)) N) N) N) N
  let S3 := intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
              corr N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) h3 *
              corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N)) N) N) N
  -- Step 1: 1D CS in x -> T5^2 <= L2sq(f0) * S1
  have hstep1 : T5 N f0 f1 f2 f3 f4 * T5 N f0 f1 f2 f3 f4 <= L2sq N f0 * S1 := by
    have hrew : T5 N f0 f1 f2 f3 f4 =
        intFinSum (fun x => f0 x * intFinSum (fun d =>
          f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N) N := by
      unfold T5
      apply intFinSum_congr N
      intro x _
      rw [← intFinSum_mul_left]
      apply intFinSum_congr N
      intro d _
      grind
    rw [hrew]
    have hcs := intFinSum_cauchy_schwarz f0
      (fun x => intFinSum (fun d =>
        f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) N) N
    rw [expand_quad_5ap_sq N f1 f2 f3 f4 hN] at hcs
    exact hcs
  -- Step 2: 2D CS in (h1, y) -> S1^2 <= (L2sq f1)^2 * S2
  have hstep2 : S1 * S1 <= (L2sq N f1 * L2sq N f1) * S2 := by
    have hcs := intFinSum2_cauchy_schwarz
      (fun h1 y => deriv N f1 h1 y)
      (fun h1 y => intFinSum (fun d =>
        deriv N f2 ((2 * h1) % N) ((y + d) % N) *
        deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
        deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)) N)
      N N hN
    rw [sum_deriv_sq_eq_L2sq_sq N f1 hN] at hcs
    have hr :
        intFinSum (fun h1 => intFinSum (fun y =>
          intFinSum (fun d =>
            deriv N f2 ((2 * h1) % N) ((y + d) % N) *
            deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
            deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)) N *
          intFinSum (fun d =>
            deriv N f2 ((2 * h1) % N) ((y + d) % N) *
            deriv N f3 ((3 * h1) % N) ((y + 2 * d) % N) *
            deriv N f4 ((4 * h1) % N) ((y + 3 * d) % N)) N) N) N = S2 := by
      apply intFinSum_congr N
      intro h1 _
      exact expand_triple_4ap_sq N (deriv N f2 ((2 * h1) % N)) (deriv N f3 ((3 * h1) % N)) (deriv N f4 ((4 * h1) % N)) hN
    rw [hr] at hcs
    exact hcs
  -- Step 3: 3D CS in (h1, h2, z) -> S2^2 <= U2_int(f2^2) * S3
  have hstep3 : S2 * S2 <= U2_int N (fun x => f2 x * f2 x) * S3 := by
    have hcs := intFinSum3_cauchy_schwarz
      (fun h1 h2 z => deriv N (deriv N f2 ((2 * h1) % N)) h2 z)
      (fun h1 h2 z => intFinSum (fun d =>
        deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) ((z + d) % N) *
        deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N) ((z + 2 * d) % N)) N)
      N N N hN hN
    rw [sum_deriv2_sq_eq_U2_sq N inv2 f2 hN hinv2] at hcs
    have hr :
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun z =>
          intFinSum (fun d =>
            deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) ((z + d) % N) *
            deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N) ((z + 2 * d) % N)) N *
          intFinSum (fun d =>
            deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N) ((z + d) % N) *
            deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N) ((z + 2 * d) % N)) N) N) N) N = S3 := by
      apply intFinSum_congr N
      intro h1 _
      apply intFinSum_congr N
      intro h2 _
      exact expand_pair_3ap_sq N
        (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N))
        (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) hN
    rw [hr] at hcs
    exact hcs
  -- Step 4: 3D CS in (h1, h2, h3) -> S3^2 <= U4_int(f3) * U4_int(f4)
  have hstep4 : S3 * S3 <= U4_int N f3 * U4_int N f4 := by
    have hcs := intFinSum3_cauchy_schwarz
      (fun h1 h2 h3 => corr N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) h3)
      (fun h1 h2 h3 => corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N))
      N N N hN hN
    have hu3 :
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
          corr N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) h3 *
          corr N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N)) h3) N) N) N = U4_int N f3 := by
      change intFinSum (fun h1 => intFinSum (fun h2 =>
          U2_int N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N))) N) N = U4_int N f3
      have hinner : ∀ h1, h1 < N →
          intFinSum (fun h2 => U2_int N (deriv N (deriv N f3 ((3 * h1) % N)) ((2 * h2) % N))) N =
          U3_int N (deriv N f3 ((3 * h1) % N)) := by
        intro h1 _
        exact intFinSum_mul_mod_eq (fun h2 => U2_int N (deriv N (deriv N f3 ((3 * h1) % N)) h2)) N 2 inv2 hN hinv2
      rw [intFinSum_congr N hinner]
      exact intFinSum_mul_mod_eq (fun h1 => U3_int N (deriv N f3 h1)) N 3 inv3 hN hinv3
    have hu4 :
        intFinSum (fun h1 => intFinSum (fun h2 => intFinSum (fun h3 =>
          corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N) *
          corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N)) N) N) N = U4_int N f4 := by
      have hin3 : ∀ h1, h1 < N →
          intFinSum (fun h2 => intFinSum (fun h3 =>
            corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N) *
            corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N)) N) N =
          U3_int N (deriv N f4 ((4 * h1) % N)) := by
        intro h1 _
        have hin2 : ∀ h2, h2 < N →
            intFinSum (fun h3 =>
              corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N) *
              corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) ((2 * h3) % N)) N =
            U2_int N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) := by
          intro h2 _
          exact intFinSum_mul_mod_eq
            (fun h3 => corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) h3 *
                       corr N (deriv N (deriv N f4 ((4 * h1) % N)) ((3 * h2) % N)) h3)
            N 2 inv2 hN hinv2
        rw [intFinSum_congr N hin2]
        exact intFinSum_mul_mod_eq (fun h2 => U2_int N (deriv N (deriv N f4 ((4 * h1) % N)) h2)) N 3 inv3 hN hinv3
      rw [intFinSum_congr N hin3]
      exact intFinSum_mul_mod_eq (fun h1 => U3_int N (deriv N f4 h1)) N 4 (inv2 * inv2) hN (inv4_of_inv2 N inv2 hinv2)
    rw [hu3, hu4] at hcs
    exact hcs
  -- Chain Steps 1, 2, 3, 4 by exact `Int` squaring!
  let A := L2sq N f0
  let B := L2sq N f1
  let C := U2_int N (fun x => f2 x * f2 x)
  let t2 := T5 N f0 f1 f2 f3 f4 * T5 N f0 f1 f2 f3 f4
  let t4 := t2 * t2
  let t8 := t4 * t4
  -- From hstep1: t2 <= A * S1 -> t4 <= A^2 * S1^2 <= A^2 * B^2 * S2
  have h12 : t4 <= (A * A * (B * B)) * S2 := by
    have hnn : 0 <= t2 := int_sq_nonneg _
    have hsq := Int.mul_le_mul hstep1 hstep1 hnn (Int.le_trans hnn hstep1)
    have hr1 : (A * S1) * (A * S1) = (A * A) * (S1 * S1) := by grind
    rw [hr1] at hsq
    have hm2 := Int.mul_le_mul_of_nonneg_left hstep2 (int_sq_nonneg A)
    have hr2 : (A * A) * ((B * B) * S2) = (A * A * (B * B)) * S2 := by grind
    rw [hr2] at hm2
    exact Int.le_trans hsq hm2
  -- Square h12 and plug hstep3: t8 <= (A^4 * B^4 * C) * S3
  have h123 : t8 <= (((A * A) * (A * A)) * ((B * B) * (B * B)) * C) * S3 := by
    have hnn : 0 <= t4 := int_sq_nonneg _
    have hsq := Int.mul_le_mul h12 h12 hnn (Int.le_trans hnn h12)
    have hr1 : ((A * A * (B * B)) * S2) * ((A * A * (B * B)) * S2) =
               (((A * A) * (A * A)) * ((B * B) * (B * B))) * (S2 * S2) := by grind
    rw [hr1] at hsq
    have hnn_ab : 0 <= ((A * A) * (A * A)) * ((B * B) * (B * B)) :=
      Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have hm3 := Int.mul_le_mul_of_nonneg_left hstep3 hnn_ab
    have hr2 : (((A * A) * (A * A)) * ((B * B) * (B * B))) * (C * S3) =
               (((A * A) * (A * A)) * ((B * B) * (B * B)) * C) * S3 := by grind
    rw [hr2] at hm3
    exact Int.le_trans hsq hm3
  -- Square h123 and plug hstep4: t8^2 <= A^8 * B^8 * C^2 * U4(f3) * U4(f4)
  have hnn8 : 0 <= t8 := int_sq_nonneg _
  have hsq8 := Int.mul_le_mul h123 h123 hnn8 (Int.le_trans hnn8 h123)
  have hr3 : ((((A * A) * (A * A)) * ((B * B) * (B * B)) * C) * S3) *
             ((((A * A) * (A * A)) * ((B * B) * (B * B)) * C) * S3) =
             ((((A * A) * (A * A)) * ((A * A) * (A * A))) *
              (((B * B) * (B * B)) * ((B * B) * (B * B))) * (C * C)) * (S3 * S3) := by grind
  rw [hr3] at hsq8
  have hnn_abc : 0 <= (((A * A) * (A * A)) * ((A * A) * (A * A))) *
                      (((B * B) * (B * B)) * ((B * B) * (B * B))) * (C * C) :=
    Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _)
  have hm4 := Int.mul_le_mul_of_nonneg_left hstep4 hnn_abc
  have hr4 : ((((A * A) * (A * A)) * ((A * A) * (A * A))) *
              (((B * B) * (B * B)) * ((B * B) * (B * B))) * (C * C)) *
             (U4_int N f3 * U4_int N f4) =
             (((A * A) * (A * A)) * ((A * A) * (A * A))) *
             (((B * B) * (B * B)) * ((B * B) * (B * B))) * (C * C) * U4_int N f3 * U4_int N f4 := by grind
  rw [hr4] at hm4
  exact Int.le_trans hsq8 hm4

end Erdos142.Gowers5AP
