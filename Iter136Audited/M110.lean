set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M110 — Exact 2D Symplectic Self-Duality, Bilinear-Orthogonal Parallelograms, and Collective Mixed Linear-Quadratic Spectrum Extraction over `F_5^n`

- **Original atlas filename:** `M03_SymplecticSelfDuality_BilinearOrthoCore.lean`
- **Namespace:** `Erdos142.M03SymplecticSelfDuality`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4 syntax, tactic-scoping, and API issues (semicolon-separated
`structure Cyc5` fields on one line, single-line `by ...; ...` tactic-block scoping errors,
the `intFinSum_swap` zero-case rewrite, `f5Add` unfolding scope in `f5Add_assoc` and
`intFinSum_f5_translate`, the `f5Add_zero_right` base case, Mathlib-only `push_cast`, and
deprecated `Int.ofNat_pos.mpr`). No mathematical defects were found in any of the 59 original
theorem statements. All 59 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, accompanied by 9 supplementary lemmas and
non-vacuity theorems (`intFinSum_nonneg`, `intFinSum_le_single`,
`gnorm_quadMixedDFT_le_parseval`, `f5Scale_lt`, `f5Dot_scale_left`,
`f5Dot_self_second_diff`, `nonvacuity_m03_transpose_graph_duality_asymmetric`,
`nonvacuity_m03_bilinear_ortho_and_collective_extraction`, and
`nonvacuity_m03_nontrivial_bilinear_ortho_witness_n2`).

**Exact formal boundary:** For arbitrary dimension `n : Nat`, codimension `d2 : Nat`, and
arbitrary `f : Nat → Int`, this module machine-checks in exact `Z[ζ_5]` trace arithmetic:
1. Exact 2D symplectic Fourier self-duality of the multiplicative-derivative spectrum
   `W_cyc n f h g = |dft5 n (Δ_h f) g|^2` (`f5_bilinear_spectrum_symplectic_self_duality`);
2. Exact transpose-graph duality `∑_h W_spec n f h (M h) = ∑_b W_spec n f b (MT b)` for
   arbitrary adjoint pairs `(M, MT)` (`m03_transpose_graph_duality_exact`);
3. Exact `d2`-dimensional bilinear-orthogonal parallelogram identity
   `∑_{c, h} W_spec n f h (M c h) = 4 * 5^{d2} * ∑_{B(h, d) = 0} C_f(x, h, d)`
   (`m03_bilinear_ortho_parallelogram_identity`);
4. Exact symmetric bilinear-to-mixed-`L^4` Parseval identity
   `5^n * ∑_h W_spec n f h (M h) = ∑_ℓ gnorm (|u_ℓ|^2)` and `L^2` Parseval
   `∑_ℓ gnorm u_ℓ = 4 * 5^n * L2_f5 n f` (`m03_symmetric_quad_u2_parseval_exact`,
   `quadMixedDFT_parseval_exact`);
5. Exact Galois-norm Cauchy-Schwarz bound `2 * gnorm (u * conj u) ≤ (gnorm u)^2`
   (`cyc5_gnorm_sq_lb`) and collective mixed linear-quadratic correlation extraction
   `2 * 5^{d2} * ∑_{B(h, d) = 0} C_f(x, h, d) ≤ L2_f5 n f * ∑_c M_max c`
   (`m03_bilinear_ortho_forces_collective_mixed_linquad_corr`);
6. Non-vacuity of all conditional hypotheses via an explicit asymmetric adjoint pair on
   `F_5^2` and an all-dimension non-degenerate symmetric quadratic family on `F_5^n`.

This module does not formalize Gowers `U^3` inverse theory, Bogolyubov-Ruzsa / Sanders
quasi-polynomial bounds, or density bounds for 4-AP-free subsets, and does not resolve
Erdős Problem #142.
-/

namespace Erdos142.M03SymplecticSelfDuality

/-! ### Part 1: Finite Sums over `Int`, `F_5^n` Group/Dot Arithmetic & `Z[ζ_5]` Ring -/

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

theorem intFinSum_mono {f g : Nat → Int} :
    ∀ k, (∀ i, i < k → f i <= g i) → intFinSum f k <= intFinSum g k
  | 0, _ => Int.le_refl 0
  | k + 1, h => by
    simp only [intFinSum]
    have h1 := intFinSum_mono k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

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
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
    have hn : 0 <= -x := by omega
    have h1 := Int.mul_nonneg hn hn
    have h2 : (-x) * (-x) = x * x := by grind
    omega

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def f5Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (5 - x % 5) % 5 + 5 * f5Neg n (x / 5)

def f5Sub (n x y : Nat) : Nat := f5Add n x (f5Neg n y)

def f5Dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => ((x % 5) * (y % 5) + f5Dot n (x / 5) (y / 5)) % 5

theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt (x % 5 + y % 5) (by omega : 0 < 5)
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp at hx
    simp [f5Add, hx]
  | n + 1, x, hx => by
    simp only [f5Add, Nat.zero_mod, Nat.add_zero, Nat.zero_div, Nat.mod_mod]
    rw [Nat.pow_succ] at hx
    rw [f5Add_zero_right n (x / 5) ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)]
    have hdm := Nat.div_add_mod x 5
    omega

theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

theorem f5Add_assoc : ∀ n x y z, f5Add n (f5Add n x y) z = f5Add n x (f5Add n y z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    simp only [f5Add]
    have hm1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) % 5 = (x % 5 + y % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd1 : ((x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)) / 5 = f5Add n (x / 5) (y / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hm2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) % 5 = (y % 5 + z % 5) % 5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hd2 : ((y % 5 + z % 5) % 5 + 5 * f5Add n (y / 5) (z / 5)) / 5 = f5Add n (y / 5) (z / 5) := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [hm1, hd1, hm2, hd2, f5Add_assoc n (x / 5) (y / 5) (z / 5)]
    congr 1
    omega

theorem f5Add_neg_self : ∀ n x, f5Add n x (f5Neg n x) = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [f5Add, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Add_neg_self n (x / 5)]
    have h0 : (x % 5 + (5 - x % 5) % 5) % 5 = 0 := by omega
    rw [h0]

theorem f5Sub_add_cancel (n x y : Nat) (hx : x < 5 ^ n) : f5Add n (f5Sub n x y) y = x := by
  unfold f5Sub
  rw [f5Add_assoc, f5Add_comm n (f5Neg n y) y, f5Add_neg_self, f5Add_zero_right n x hx]

theorem f5Sub_self (n x : Nat) : f5Sub n x x = 0 := f5Add_neg_self n x

theorem f5Dot_comm : ∀ n x y, f5Dot n x y = f5Dot n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Dot]
    rw [Nat.mul_comm (x % 5) (y % 5), f5Dot_comm n (x / 5) (y / 5)]

theorem f5Dot_add_right : ∀ n g x y, f5Dot n g (f5Add n x y) = (f5Dot n g x + f5Dot n g y) % 5
  | 0, _, _, _ => rfl
  | n + 1, g, x, y => by
    simp only [f5Dot, f5Add]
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

theorem f5Dot_neg_swap : ∀ m a b, f5Dot m (f5Neg m a) b = f5Dot m a (f5Neg m b)
  | 0, _, _ => rfl
  | q + 1, a, b => by
    simp only [f5Dot, f5Neg]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add, f5Dot_neg_swap q]
    have ha := Nat.mod_lt a (by omega : 0 < 5)
    have hb := Nat.mod_lt b (by omega : 0 < 5)
    have h2 : ((5 - a % 5) % 5 * (b % 5)) % 5 = ((a % 5) * ((5 - b % 5) % 5)) % 5 := by
      match hA : a % 5, hB : b % 5 with
      | 0, _ | _, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 1 | 2, 2 | 2, 3 | 2, 4
      | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp
      | _ + 5, _ => omega
      | _, _ + 5 => omega
    rw [Nat.add_mod, h2, ← Nat.add_mod]

theorem f5Dot_neg_left (n g x : Nat) : (f5Dot n (f5Neg n g) x + f5Dot n g x) % 5 = 0 := by
  rw [← f5Dot_add_left, f5Add_comm, f5Add_neg_self]
  have hz : ∀ m y, f5Dot m 0 y = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ q ih => intro y; simp [f5Dot, ih]
  rw [hz]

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
        simp only [f5Add]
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

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def cZero : Cyc5 := ⟨0, 0, 0, 0, 0⟩
def cAdd (a b : Cyc5) : Cyc5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def cScale (k : Int) (a : Cyc5) : Cyc5 := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4⟩
def cConj (a : Cyc5) : Cyc5 := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩
def cSigma2 (a : Cyc5) : Cyc5 := ⟨a.c0, a.c3, a.c1, a.c4, a.c2⟩

def cMul (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 * b.c0 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c4 + a.c4 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

def cTrace (a : Cyc5) : Int := 4 * a.c0 - a.c1 - a.c2 - a.c3 - a.c4
def gnorm (a : Cyc5) : Int := cTrace (cMul a (cConj a))

def zetaPow (r : Nat) : Cyc5 :=
  match r % 5 with
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 0, 1⟩

def cycFinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => cZero
  | k + 1 => cAdd (cycFinSum f k) (f k)

theorem cAdd_zero_left (a : Cyc5) : cAdd cZero a = a := by
  cases a; simp [cAdd, cZero]

theorem cTrace_add (a b : Cyc5) : cTrace (cAdd a b) = cTrace a + cTrace b := by
  cases a; cases b; simp [cTrace, cAdd]; omega

theorem cTrace_zero : cTrace cZero = 0 := rfl

theorem cTrace_scale (k : Int) (a : Cyc5) : cTrace (cScale k a) = k * cTrace a := by
  cases a; simp [cTrace, cScale]; grind

theorem cTrace_conj (a : Cyc5) : cTrace (cConj a) = cTrace a := by
  cases a; simp [cTrace, cConj]; omega

theorem cConj_add (a b : Cyc5) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  cases a; cases b; simp [cConj, cAdd]

theorem cConj_zero : cConj cZero = cZero := rfl

theorem cConj_scale (k : Int) (a : Cyc5) : cConj (cScale k a) = cScale k (cConj a) := by
  cases a; simp [cConj, cScale]

theorem cMul_add_left (a b c : Cyc5) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_add_right (a b c : Cyc5) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  cases a; cases b; cases c; simp [cMul, cAdd]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_zero_left (a : Cyc5) : cMul cZero a = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_zero_right (a : Cyc5) : cMul a cZero = cZero := by
  cases a; simp [cMul, cZero]

theorem cMul_comm (a b : Cyc5) : cMul a b = cMul b a := by
  cases a; cases b; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_assoc (a b c : Cyc5) : cMul (cMul a b) c = cMul a (cMul b c) := by
  cases a; cases b; cases c; simp [cMul]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_left (k : Int) (a b : Cyc5) : cMul (cScale k a) b = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem cMul_scale_right (k : Int) (a b : Cyc5) : cMul a (cScale k b) = cScale k (cMul a b) := by
  cases a; cases b; simp [cMul, cScale]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem gnorm_nonneg (a : Cyc5) : 0 <= gnorm a := by
  cases a with
  | mk a0 a1 a2 a3 a4 =>
    have hid : gnorm ⟨a0, a1, a2, a3, a4⟩ =
        (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a0 - a3) * (a0 - a3) + (a0 - a4) * (a0 - a4) +
        (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
        (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) := by
      simp [gnorm, cTrace, cMul, cConj]
      grind
    rw [hid]
    have h01 := int_sq_nonneg (a0 - a1)
    have h02 := int_sq_nonneg (a0 - a2)
    have h03 := int_sq_nonneg (a0 - a3)
    have h04 := int_sq_nonneg (a0 - a4)
    have h12 := int_sq_nonneg (a1 - a2)
    have h13 := int_sq_nonneg (a1 - a3)
    have h14 := int_sq_nonneg (a1 - a4)
    have h23 := int_sq_nonneg (a2 - a3)
    have h24 := int_sq_nonneg (a2 - a4)
    have h34 := int_sq_nonneg (a3 - a4)
    omega

theorem cyc5_gnorm_sq_lb (u : Cyc5) : 2 * gnorm (cMul u (cConj u)) <= gnorm u * gnorm u := by
  have hnn := gnorm_nonneg (cMul u (cSigma2 u))
  have hid : gnorm u * gnorm u - 2 * gnorm (cMul u (cConj u)) = 2 * gnorm (cMul u (cSigma2 u)) := by
    cases u; simp [gnorm, cTrace, cMul, cConj, cSigma2]; grind
  omega

theorem zetaPow_mul (a b : Nat) : cMul (zetaPow a) (zetaPow b) = zetaPow (a + b) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  have hb := Nat.mod_lt b (by omega : 0 < 5)
  rw [Nat.add_mod a b 5]
  match ha' : a % 5, hb' : b % 5 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp [cMul]
  | _ + 5, _ => omega
  | _, _ + 5 => omega

theorem cConj_zetaPow (a : Nat) : cConj (zetaPow a) = zetaPow (5 - a % 5) := by
  unfold zetaPow
  have ha := Nat.mod_lt a (by omega : 0 < 5)
  match ha' : a % 5 with
  | 0 | 1 | 2 | 3 | 4 => simp [cConj]
  | _ + 5 => omega

theorem zetaPow_dot_neg (n g x : Nat) :
    cConj (zetaPow (f5Dot n g x)) = zetaPow (f5Dot n (f5Neg n g) x) := by
  rw [cConj_zetaPow]
  unfold zetaPow
  have h0 := f5Dot_neg_left n g x
  have hlt1 : f5Dot n (f5Neg n g) x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ m => simp only [f5Dot]; exact Nat.mod_lt _ (by omega)
  have hlt2 : f5Dot n g x < 5 := by
    cases n with
    | zero => simp [f5Dot]
    | succ m => simp only [f5Dot]; exact Nat.mod_lt _ (by omega)
  have heq : (5 - f5Dot n g x % 5) % 5 = f5Dot n (f5Neg n g) x % 5 := by
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1]
    omega
  rw [heq]

theorem cycFinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → cycFinSum f k = cycFinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cycFinSum]
    rw [cycFinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cycFinSum_add (f g : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cAdd (f i) (g i)) k = cAdd (cycFinSum f k) (cycFinSum g k)
  | 0 => by simp [cycFinSum, cAdd_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_add f g k]
    cases cycFinSum f k; cases cycFinSum g k; cases f k; cases g k
    simp [cAdd]
    omega

theorem cycFinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul c (f i)) k = cMul c (cycFinSum f k)
  | 0 => by simp [cycFinSum, cMul_zero_right]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_left c f k, cMul_add_left]

theorem cycFinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, cycFinSum (fun i => cMul (f i) c) k = cMul (cycFinSum f k) c
  | 0 => by simp [cycFinSum, cMul_zero_left]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cycFinSum_mul_right c f k, cMul_add_right]

theorem cycFinSum_conj (f : Nat → Cyc5) :
    ∀ k, cConj (cycFinSum f k) = cycFinSum (fun i => cConj (f i)) k
  | 0 => by simp [cycFinSum, cConj_zero]
  | k + 1 => by
    simp only [cycFinSum]
    rw [cConj_add, cycFinSum_conj f k]

theorem cycFinSum_trace (f : Nat → Cyc5) :
    ∀ k, cTrace (cycFinSum f k) = intFinSum (fun i => cTrace (f i)) k
  | 0 => by simp [cycFinSum, intFinSum, cTrace_zero]
  | k + 1 => by
    simp only [cycFinSum, intFinSum]
    rw [cTrace_add, cycFinSum_trace f k]

theorem cycFinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, cycFinSum f (5 * m) = cycFinSum (fun r => cycFinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [cycFinSum, cAdd, cZero]
  | m + 1 => by
    have hs : ∀ k, cycFinSum f (5 * m + k) =
        cAdd (cycFinSum f (5 * m)) (cycFinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero =>
        cases cycFinSum f (5 * m)
        simp [cycFinSum, cAdd, cZero]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [cycFinSum]
        rw [ihr, Nat.add_comm r (5 * m)]
        cases cycFinSum f (5 * m)
        cases cycFinSum (fun r => f (r + 5 * m)) r
        cases f (5 * m + r)
        simp [cAdd]
        omega
    rw [Nat.mul_succ, hs 5, cycFinSum_base5_split f m, ← cycFinSum_add]
    apply cycFinSum_congr 5
    intro r _
    simp [cycFinSum]

theorem f5_char_orthog_trace (u : Cyc5) :
    ∀ n a, a < 5 ^ n →
      cTrace (cMul u (cycFinSum (fun x => zetaPow (f5Dot n a x)) (5 ^ n))) =
      if a = 0 then ((5 ^ n : Nat) : Int) * cTrace u else 0
  | 0, a, ha => by
    simp at ha
    subst ha
    simp [cycFinSum, f5Dot, zetaPow, cAdd_zero_left]
    cases u
    simp [cMul, cTrace]
  | n + 1, a, ha => by
    rw [Nat.pow_succ 5 n, Nat.mul_comm, cycFinSum_base5_split]
    have hfact : ∀ r, r < 5 →
        cycFinSum (fun q => zetaPow (f5Dot (n + 1) a (r + 5 * q))) (5 ^ n) =
        cMul (zetaPow ((a % 5) * r)) (cycFinSum (fun q => zetaPow (f5Dot n (a / 5) q)) (5 ^ n)) := by
      intro r hr
      rw [← cycFinSum_mul_left]
      apply cycFinSum_congr (5 ^ n)
      intro q _
      simp only [f5Dot]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add, zetaPow_mul]
      unfold zetaPow
      rw [Nat.mod_mod]
    rw [cycFinSum_congr 5 hfact, cycFinSum_mul_right, ← cMul_assoc]
    have ha_div : a / 5 < 5 ^ n := by
      rw [Nat.pow_succ] at ha
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr ha
    have ih := f5_char_orthog_trace (cMul u (cycFinSum (fun r => zetaPow ((a % 5) * r)) 5)) n (a / 5) ha_div
    rw [ih]
    have h1d : ∀ d : Fin 5,
        cTrace (cMul u (cycFinSum (fun r => zetaPow (d.val * r)) 5)) =
        if d.val = 0 then 5 * cTrace u else 0 := by
      intro d
      match d with
      | ⟨0, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨1, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨2, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨3, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
      | ⟨4, _⟩ => cases u; simp [cycFinSum, zetaPow, cAdd, cZero, cMul, cTrace]; omega
    have h1d' := h1d ⟨a % 5, Nat.mod_lt a (by omega)⟩
    have hdiv_mod := Nat.div_add_mod a 5
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.zero_div, Nat.zero_mod, ite_true] at h1d' ⊢
      rw [h1d', Int.natCast_mul]
      grind
    · simp only [ha0, ite_false]
      by_cases hd0 : a / 5 = 0
      · have hm_nz : a % 5 ≠ 0 := by omega
        simp only [hd0, ite_true]
        simp only [hm_nz, ite_false] at h1d'
        rw [h1d']
        simp
      · simp [hd0]

/-! ### Part 2: THEOREMS 1 & 2 — EXACT 2D SYMPLECTIC SELF-DUALITY & ALL-MATRIX TRANSPOSE DUALITY -/

def dft5 (n : Nat) (F : Nat → Int) (g : Nat) : Cyc5 :=
  cycFinSum (fun x => cScale (F x) (zetaPow (f5Dot n g x))) (5 ^ n)

def W_cyc (n : Nat) (f : Nat → Int) (h g : Nat) : Cyc5 :=
  let u := dft5 n (fun x => f x * f (f5Add n x h)) g
  cMul u (cConj u)

def W_spec (n : Nat) (f : Nat → Int) (h g : Nat) : Int := cTrace (W_cyc n f h g)

/-- Key 1-Line Physical Expansion of `W_spec n f h g`:
    `W_spec n f h g = ∑_{x, d} f(x) f(x+h) f(x+d) f(x+h+d) * cTrace(ζ_5^{⟨g, d⟩})`. -/
theorem W_spec_eq_parallelogram_sum (n : Nat) (f : Nat → Int) (h g : Nat) :
    W_spec n f h g =
    intFinSum (fun x => intFinSum (fun d =>
      (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
      cTrace (zetaPow (f5Dot n g d))) (5 ^ n)) (5 ^ n) := by
  simp only [W_spec, W_cyc, dft5]
  rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [← cycFinSum_mul_left, cycFinSum_trace]
  rw [← intFinSum_f5_translate
      (fun y => cTrace (cMul (cScale (f x * f (f5Add n x h)) (zetaPow (f5Dot n g x)))
        (cConj (cScale (f y * f (f5Add n y h)) (zetaPow (f5Dot n g y)))))) n x]
  apply intFinSum_congr (5 ^ n)
  intro d _
  rw [f5Add_comm n d x, cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
  have hz : cTrace (cMul (zetaPow (f5Dot n g x)) (cConj (zetaPow (f5Dot n g (f5Add n x d))))) =
            cTrace (zetaPow (f5Dot n g d)) := by
    rw [zetaPow_dot_neg, zetaPow_mul]
    have h1 : zetaPow (f5Dot n g x + f5Dot n (f5Neg n g) (f5Add n x d)) =
              cConj (zetaPow (f5Dot n g d)) := by
      rw [zetaPow_dot_neg]
      unfold zetaPow
      rw [f5Dot_add_right, Nat.add_mod (f5Dot n g x), Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc, Nat.add_comm (f5Dot n g x),
          Nat.add_mod (_ + _), f5Dot_neg_left, Nat.zero_add, Nat.mod_mod]
    rw [h1, cTrace_conj]
  rw [hz]
  grind

/-- **MAIN THEOREM 1 (EXACT 2D SYMPLECTIC FOURIER SELF-DUALITY OF `W_cyc` IN `Z[ζ_5]`)**:
    For EVERY `n : Nat`, EVERY `f : F_5^n → Int`, and EVERY `(a, b) ∈ F_5^n × F_5^n` (`b < 5^n`):
      `∑_{h, g < 5^n} cTrace (W_cyc n f h g * ζ_5^{a·h + b·g}) = 5^n * W_spec n f b a`. -/
theorem f5_bilinear_spectrum_symplectic_self_duality (n : Nat) (f : Nat → Int) (a b : Nat)
    (hb : b < 5 ^ n) :
    intFinSum (fun h => intFinSum (fun g =>
      cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot n a h + f5Dot n b g)))) (5 ^ n)) (5 ^ n) =
    ((5 ^ n : Nat) : Int) * W_spec n f b a := by
  have hpt : ∀ h g, cTrace (cMul (W_cyc n f h g) (zetaPow (f5Dot n a h + f5Dot n b g))) =
      intFinSum (fun x => intFinSum (fun d =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n)) (5 ^ n) := by
    intro h g
    simp only [W_cyc, dft5]
    rw [cycFinSum_conj, ← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    rw [← intFinSum_f5_translate _ n x]
    apply intFinSum_congr (5 ^ n)
    intro d _
    rw [f5Add_comm n d x, cConj_scale, cMul_scale_left, cMul_scale_right, cMul_scale_left,
        cMul_scale_left, cTrace_scale, cTrace_scale]
    have hz : cMul (cMul (zetaPow (f5Dot n g x)) (cConj (zetaPow (f5Dot n g (f5Add n x d)))))
                   (zetaPow (f5Dot n a h + f5Dot n b g)) =
              cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)) := by
      rw [zetaPow_dot_neg, zetaPow_mul, zetaPow_mul, zetaPow_mul]
      unfold zetaPow
      have h1 : (f5Dot n g x + f5Dot n (f5Neg n g) (f5Add n x d) + (f5Dot n a h + f5Dot n b g)) % 5 =
                (f5Dot n a h + f5Dot n (f5Sub n b d) g) % 5 := by
        rw [f5Dot_add_right, Nat.add_mod (f5Dot n g x + _), Nat.add_mod (f5Dot n g x), Nat.mod_mod,
            ← Nat.add_mod (f5Dot n g x), ← Nat.add_assoc, Nat.add_comm (f5Dot n g x),
            Nat.add_mod (_ + _), f5Dot_neg_left, Nat.zero_add, Nat.mod_mod, ← Nat.add_mod]
        have hbd : (f5Dot n (f5Neg n g) d + f5Dot n b g) % 5 = f5Dot n (f5Sub n b d) g := by
          rw [f5Dot_neg_swap, f5Dot_comm n g (f5Neg n d), Nat.add_comm, ← f5Dot_add_left]
          rfl
        have hre : f5Dot n (f5Neg n g) d + (f5Dot n a h + f5Dot n b g) =
                   f5Dot n a h + (f5Dot n (f5Neg n g) d + f5Dot n b g) := by omega
        rw [hre, Nat.add_mod (f5Dot n a h), hbd]
        omega
      rw [h1]
    rw [hz]
    grind
  rw [intFinSum_congr (5 ^ n) (fun h _ => intFinSum_congr (5 ^ n) (fun g _ => hpt h g))]
  have hinner_h : ∀ h, h < 5 ^ n →
      intFinSum (fun g => intFinSum (fun x => intFinSum (fun d =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      ((5 ^ n : Nat) : Int) * intFinSum (fun x =>
        (f x * f (f5Add n x b) * f (f5Add n x h) * f (f5Add n (f5Add n x h) b)) *
        cTrace (zetaPow (f5Dot n a h))) (5 ^ n) := by
    intro h _
    rw [intFinSum_swap, ← intFinSum_mul_left]
    apply intFinSum_congr (5 ^ n)
    intro x _
    rw [intFinSum_swap]
    have hd_sum : ∀ d, d < 5 ^ n →
        intFinSum (fun g =>
          (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
          cTrace (cMul (zetaPow (f5Dot n a h)) (zetaPow (f5Dot n (f5Sub n b d) g)))) (5 ^ n) =
        if d = b then
          ((5 ^ n : Nat) : Int) *
            ((f x * f (f5Add n x b) * f (f5Add n x h) * f (f5Add n (f5Add n x h) b)) *
             cTrace (zetaPow (f5Dot n a h)))
        else 0 := by
      intro d hd
      rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left,
          f5_char_orthog_trace (zetaPow (f5Dot n a h)) n (f5Sub n b d) (f5Add_lt n _ _)]
      have hiff : f5Sub n b d = 0 ↔ d = b := by
        constructor
        · intro h0
          have hcan := f5Sub_add_cancel n b d hb
          rw [h0, f5Add_comm, f5Add_zero_right n d hd] at hcan
          exact hcan
        · intro he
          subst d
          exact f5Sub_self n b
      by_cases he : d = b
      · subst d
        simp only [hiff.mpr rfl, ite_true]
        have hcomm : f5Add n (f5Add n x b) h = f5Add n (f5Add n x h) b := by
          rw [f5Add_assoc, f5Add_comm n b h, ← f5Add_assoc]
        rw [hcomm]
        grind
      · have hne : f5Sub n b d ≠ 0 := fun h0 => he (hiff.mp h0)
        simp [he, hne]
    rw [intFinSum_congr (5 ^ n) hd_sum, intFinSum_indicator (fun _ => _) b (5 ^ n) hb]
  rw [intFinSum_congr (5 ^ n) hinner_h, intFinSum_mul_left, intFinSum_swap]
  rw [W_spec_eq_parallelogram_sum n f b a]

/-- **MAIN THEOREM 2 (EXACT TRANSPOSE-GRAPH DUALITY FOR ALL ADJOINT LINEAR MAPS `M, M^T` ON `F_5^n`)**:
    For EVERY `n : Nat`, EVERY `f : F_5^n → Int`, and ANY pair `(M, MT)` with `⟨M h, b⟩ = ⟨h, MT b⟩` (mod 5):
      `∑_{h < 5^n} W_spec n f h (M h) = ∑_{b < 5^n} W_spec n f b (MT b)`. -/
theorem m03_transpose_graph_duality_exact (n : Nat) (f : Nat → Int) (M MT : Nat → Nat)
    (hM_lt : ∀ h, h < 5 ^ n → M h < 5 ^ n) (hMT_lt : ∀ b, b < 5 ^ n → MT b < 5 ^ n)
    (hadj : ∀ h b, h < 5 ^ n → b < 5 ^ n → f5Dot n (M h) b = f5Dot n h (MT b)) :
    intFinSum (fun h => W_spec n f h (M h)) (5 ^ n) =
    intFinSum (fun b => W_spec n f b (MT b)) (5 ^ n) := by
  have _ := And.intro hM_lt hMT_lt
  rw [intFinSum_congr (5 ^ n) (fun h _ => W_spec_eq_parallelogram_sum n f h (M h))]
  rw [intFinSum_congr (5 ^ n) (fun b _ => W_spec_eq_parallelogram_sum n f b (MT b))]
  rw [intFinSum_swap]
  conv => rhs; rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro b hb
  apply intFinSum_congr (5 ^ n)
  intro h hh
  have hcomm : f5Add n (f5Add n x b) h = f5Add n (f5Add n x h) b := by
    rw [f5Add_assoc, f5Add_comm n b h, ← f5Add_assoc]
  rw [hadj h b hh hb, f5Dot_comm n h (MT b), hcomm]
  grind

/-! ### Part 3: THEOREMS 3, 4 & 5 — BILINEAR-ORTHOGONAL PARALLELOGRAMS & COLLECTIVE MIXED LINEAR-QUADRATIC EXTRACTION -/

/-- **MAIN THEOREM 3 (EXACT `d2`-DIMENSIONAL BILINEAR-ORTHOGONAL PARALLELOGRAM IDENTITY)**:
    For ANY bilinear map `B : F_5^n × F_5^n → F_5^{d2}` with adjoint family `M_c` (`⟨M_c h, d⟩ = ⟨c, B(h, d)⟩`):
      `∑_{c < 5^{d2}} ∑_{h < 5^n} W_spec n f h (M_c h) = 4 * 5^{d2} * ∑_{x, h, d : B(h, d) = 0} C_f(x, h, d)`. -/
theorem m03_bilinear_ortho_parallelogram_identity (n d2 : Nat) (f : Nat → Int)
    (B : Nat → Nat → Nat) (M : Nat → Nat → Nat)
    (hB_lt : ∀ h d, h < 5 ^ n → d < 5 ^ n → B h d < 5 ^ d2)
    (hadj : ∀ c h d, c < 5 ^ d2 → h < 5 ^ n → d < 5 ^ n → f5Dot n (M c h) d = f5Dot d2 c (B h d)) :
    intFinSum (fun c => intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n)) (5 ^ d2) =
    4 * ((5 ^ d2 : Nat) : Int) *
      intFinSum (fun h => intFinSum (fun d => intFinSum (fun x =>
        if B h d = 0 then f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h) else 0)
        (5 ^ n)) (5 ^ n)) (5 ^ n) := by
  rw [intFinSum_congr (5 ^ d2) (fun c _ => intFinSum_congr (5 ^ n) (fun h _ => W_spec_eq_parallelogram_sum n f h (M c h)))]
  rw [intFinSum_swap, ← intFinSum_mul_left]
  apply intFinSum_congr (5 ^ n)
  intro h hh
  rw [intFinSum_swap, ← intFinSum_mul_left]
  have hsw :
      intFinSum (fun x => intFinSum (fun c => intFinSum (fun d =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (zetaPow (f5Dot n (M c h) d))) (5 ^ n)) (5 ^ d2)) (5 ^ n) =
      intFinSum (fun d => intFinSum (fun x => intFinSum (fun c =>
        (f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h)) *
        cTrace (zetaPow (f5Dot n (M c h) d))) (5 ^ d2)) (5 ^ n)) (5 ^ n) := by
    rw [intFinSum_congr (5 ^ n) (fun x _ => intFinSum_swap _ (5 ^ d2) (5 ^ n)), intFinSum_swap]
  rw [hsw]
  apply intFinSum_congr (5 ^ n)
  intro d hd
  rw [← intFinSum_mul_left]
  apply intFinSum_congr (5 ^ n)
  intro x _
  rw [intFinSum_congr (5 ^ d2) (fun c hc => by rw [hadj c h d hc hh hd, f5Dot_comm d2 c (B h d)])]
  rw [intFinSum_mul_left, ← cycFinSum_trace]
  have hid1 : cTrace (cycFinSum (fun c => zetaPow (f5Dot d2 (B h d) c)) (5 ^ d2)) =
              cTrace (cMul (zetaPow 0) (cycFinSum (fun c => zetaPow (f5Dot d2 (B h d) c)) (5 ^ d2))) := by
    congr 1
    cases cycFinSum (fun c => zetaPow (f5Dot d2 (B h d) c)) (5 ^ d2)
    simp [zetaPow, cMul]
  rw [hid1, f5_char_orthog_trace (zetaPow 0) d2 (B h d) (hB_lt h d hh hd)]
  have htr0 : cTrace (zetaPow 0) = 4 := rfl
  rw [htr0]
  by_cases h0 : B h d = 0
  · simp only [h0, ite_true]
    grind
  · simp [h0]

def quadMixedDFT (n : Nat) (f : Nat → Int) (Q : Nat → Nat) (l : Nat) : Cyc5 :=
  cycFinSum (fun x => cScale (f x) (zetaPow (Q x + f5Dot n l x))) (5 ^ n)

/-- **MAIN THEOREM 4 (EXACT SYMMETRIC BILINEAR-TO-MIXED-`L^4` SPECTRUM IDENTITY)**:
    Whenever `M` is the symmetric bilinear derivative of a quadratic phase `Q` on `F_5^n`
    (`(Q(x+h+d) + Q(x)) % 5 = (Q(x+h) + Q(x+d) + ⟨M h, d⟩) % 5`):
      `5^n * ∑_{h < 5^n} W_spec n f h (M h) = ∑_{ℓ < 5^n} gnorm (u_ℓ * conj u_ℓ)` (`u_ℓ = quadMixedDFT n f Q ℓ`). -/
theorem m03_symmetric_quad_u2_parseval_exact (n : Nat) (f : Nat → Int) (Q M : Nat → Nat)
    (hderiv2 : ∀ x h d, x < 5 ^ n → h < 5 ^ n → d < 5 ^ n →
      (Q (f5Add n (f5Add n x d) h) + Q x) % 5 =
      (Q (f5Add n x h) + Q (f5Add n x d) + f5Dot n (M h) d) % 5) :
    ((5 ^ n : Nat) : Int) * intFinSum (fun h => W_spec n f h (M h)) (5 ^ n) =
    intFinSum (fun l => gnorm (cMul (quadMixedDFT n f Q l) (cConj (quadMixedDFT n f Q l)))) (5 ^ n) := by
  have hR1 : ∀ l, gnorm (cMul (quadMixedDFT n f Q l) (cConj (quadMixedDFT n f Q l))) =
      intFinSum (fun x0 => intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        (f x0 * f x1 * f x2 * f x3) *
        cTrace (cMul (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3))))
                     (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) l)))) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro l
    unfold gnorm quadMixedDFT
    have hc_self : ∀ u : Cyc5, cConj (cMul u (cConj u)) = cMul u (cConj u) := fun u => by
      cases u
      simp only [cConj, cMul]
      congr 1 <;> grind
    rw [hc_self]
    let A := cycFinSum (fun x => cScale (f x) (zetaPow (Q x + f5Dot n l x))) (5 ^ n)
    have hre : cMul (cMul A (cConj A)) (cMul A (cConj A)) = cMul (cMul A A) (cMul (cConj A) (cConj A)) := by
      rw [cMul_assoc, ← cMul_assoc (cConj A) A (cConj A), cMul_comm (cConj A) A,
          cMul_assoc A (cConj A) (cConj A), ← cMul_assoc]
    rw [hre]
    unfold A
    rw [cycFinSum_conj]
    rw [← cycFinSum_mul_right, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro x0 _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro x1 _
    rw [← cycFinSum_mul_right (cycFinSum (fun i => cConj (cScale (f i) (zetaPow (Q i + f5Dot n l i)))) (5 ^ n)),
        ← cycFinSum_mul_left, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro x2 _
    rw [← cycFinSum_mul_left, ← cycFinSum_mul_left, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro x3 _
    rw [cConj_scale, cConj_scale, cMul_scale_left, cMul_scale_right, cMul_scale_left, cMul_scale_right,
        cMul_scale_left, cMul_scale_left, cMul_scale_right, cMul_scale_right,
        cTrace_scale, cTrace_scale, cTrace_scale, cTrace_scale]
    have hz : cMul (cMul (zetaPow (Q x0 + f5Dot n l x0)) (zetaPow (Q x1 + f5Dot n l x1)))
                   (cMul (cConj (zetaPow (Q x2 + f5Dot n l x2))) (cConj (zetaPow (Q x3 + f5Dot n l x3)))) =
              cMul (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3))))
                   (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) l)) := by
      have hcz_mul : ∀ a b, cConj (zetaPow (a + b)) = cMul (cConj (zetaPow a)) (cConj (zetaPow b)) := fun a b => by
        rw [← zetaPow_mul]
        cases zetaPow a; cases zetaPow b
        simp [cConj, cMul]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
      rw [hcz_mul (Q x2), hcz_mul (Q x3), ← zetaPow_mul (Q x0), ← zetaPow_mul (Q x1),
          zetaPow_dot_neg, zetaPow_dot_neg]
      have hre2 :
          cMul (cMul (cMul (zetaPow (Q x0)) (zetaPow (f5Dot n l x0)))
                     (cMul (zetaPow (Q x1)) (zetaPow (f5Dot n l x1))))
               (cMul (cMul (cConj (zetaPow (Q x2))) (zetaPow (f5Dot n (f5Neg n l) x2)))
                     (cMul (cConj (zetaPow (Q x3))) (zetaPow (f5Dot n (f5Neg n l) x3)))) =
          cMul (cMul (cMul (zetaPow (Q x0)) (zetaPow (Q x1)))
                     (cMul (cConj (zetaPow (Q x2))) (cConj (zetaPow (Q x3)))))
               (cMul (cMul (zetaPow (f5Dot n l x0)) (zetaPow (f5Dot n l x1)))
                     (cMul (zetaPow (f5Dot n (f5Neg n l) x2)) (zetaPow (f5Dot n (f5Neg n l) x3)))) := by
        have h4 : ∀ a b c d : Cyc5, cMul (cMul a b) (cMul c d) = cMul (cMul a c) (cMul b d) := fun a b c d => by
          rw [cMul_assoc, ← cMul_assoc b c d, cMul_comm b c, cMul_assoc c b d, ← cMul_assoc]
        rw [h4 (zetaPow (Q x0)), h4 (cConj (zetaPow (Q x2))), h4]
      rw [hre2, zetaPow_mul (Q x0), ← hcz_mul (Q x2) (Q x3)]
      congr 1
      rw [zetaPow_mul, zetaPow_mul, zetaPow_mul]
      unfold zetaPow
      have h12 : (f5Dot n l x0 + f5Dot n l x1) % 5 = f5Dot n l (f5Add n x0 x1) :=
        (f5Dot_add_right n l x0 x1).symm
      have h34 : (f5Dot n (f5Neg n l) x2 + f5Dot n (f5Neg n l) x3) % 5 =
                 f5Dot n (f5Neg n l) (f5Add n x2 x3) :=
        (f5Dot_add_right n (f5Neg n l) x2 x3).symm
      rw [Nat.add_mod (f5Dot n l x0 + f5Dot n l x1), h12, h34, f5Dot_neg_swap, ← f5Dot_add_right, f5Dot_comm]
      unfold f5Sub
      have hlt : f5Dot n (f5Add n (f5Add n x0 x1) (f5Neg n (f5Add n x2 x3))) l < 5 := by
        cases n with
        | zero => simp [f5Dot]
        | succ m => simp only [f5Dot]; exact Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt hlt]
    rw [hz]
    grind
  rw [intFinSum_congr (5 ^ n) (fun l _ => hR1 l), intFinSum_swap]
  have hs1 : ∀ x0, x0 < 5 ^ n →
      intFinSum (fun l => intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        (f x0 * f x1 * f x2 * f x3) *
        cTrace (cMul (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3))))
                     (zetaPow (f5Dot n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) l)))) (5 ^ n)) (5 ^ n)) (5 ^ n)) (5 ^ n) =
      intFinSum (fun x1 => intFinSum (fun x2 => intFinSum (fun x3 =>
        if f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0 then
          ((5 ^ n : Nat) : Int) *
            ((f x0 * f x1 * f x2 * f x3) *
             cTrace (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3)))))
        else 0) (5 ^ n)) (5 ^ n)) (5 ^ n) := by
    intro x0 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro x1 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro x2 _
    rw [intFinSum_swap]; apply intFinSum_congr (5 ^ n); intro x3 _
    rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left]
    have hlt_sub : f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) < 5 ^ n := f5Add_lt n _ _
    rw [f5_char_orthog_trace _ n (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3)) hlt_sub]
    by_cases h0 : f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0
    · simp only [h0, ite_true]
      grind
    · simp [h0]
  rw [intFinSum_congr (5 ^ n) hs1]
  have helim : ∀ x0 x1 x2, x0 < 5 ^ n → x1 < 5 ^ n → x2 < 5 ^ n →
      intFinSum (fun x3 => if f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0 then
        ((5 ^ n : Nat) : Int) *
          ((f x0 * f x1 * f x2 * f x3) *
           cTrace (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3)))))
        else 0) (5 ^ n) =
      ((5 ^ n : Nat) : Int) *
        ((f x0 * f x1 * f x2 * f (f5Sub n (f5Add n x0 x1) x2)) *
         cTrace (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q (f5Sub n (f5Add n x0 x1) x2)))))) := by
    intro x0 x1 x2 _ _ _
    have hiff : ∀ x3, x3 < 5 ^ n →
        (f5Sub n (f5Add n x0 x1) (f5Add n x2 x3) = 0 ↔ x3 = f5Sub n (f5Add n x0 x1) x2) := by
      intro x3 hx3
      constructor
      · intro h0
        have h1' : f5Add n x2 x3 = f5Add n x0 x1 := by
          have hcan := f5Sub_add_cancel n (f5Add n x0 x1) (f5Add n x2 x3) (f5Add_lt n x0 x1)
          rw [h0, f5Add_comm, f5Add_zero_right n _ (f5Add_lt n x2 x3)] at hcan
          exact hcan
        have h2' : f5Sub n (f5Add n x0 x1) x2 = f5Sub n (f5Add n x2 x3) x2 := by rw [h1']
        rw [h2']
        unfold f5Sub
        rw [f5Add_comm n x2 x3, f5Add_assoc, f5Add_neg_self, f5Add_zero_right n x3 hx3]
      · intro he
        subst he
        have hadd : f5Add n x2 (f5Sub n (f5Add n x0 x1) x2) = f5Add n x0 x1 := by
          rw [f5Add_comm, f5Sub_add_cancel n (f5Add n x0 x1) x2 (f5Add_lt n x0 x1)]
        rw [hadd, f5Sub_self]
    have hlt_sub : f5Sub n (f5Add n x0 x1) x2 < 5 ^ n := f5Add_lt n _ _
    exact Eq.trans
      (intFinSum_congr (5 ^ n) (g := fun x3 => if x3 = f5Sub n (f5Add n x0 x1) x2 then
        ((5 ^ n : Nat) : Int) *
          ((f x0 * f x1 * f x2 * f x3) *
           cTrace (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3)))))
        else 0) (fun x3 hx3 => by simp only [hiff x3 hx3]))
      (intFinSum_indicator
        (fun x3 => ((5 ^ n : Nat) : Int) *
          ((f x0 * f x1 * f x2 * f x3) *
           cTrace (cMul (zetaPow (Q x0 + Q x1)) (cConj (zetaPow (Q x2 + Q x3))))))
        (f5Sub n (f5Add n x0 x1) x2) (5 ^ n) hlt_sub)
  rw [intFinSum_congr (5 ^ n) (fun x0 hx0 =>
        intFinSum_congr (5 ^ n) (fun x1 hx1 =>
          intFinSum_congr (5 ^ n) (fun x2 hx2 => helim x0 x1 x2 hx0 hx1 hx2)))]
  conv =>
    rhs
    rw [intFinSum_congr (5 ^ n) (fun x0 _ => by
          rw [intFinSum_congr (5 ^ n) (fun x1 _ => intFinSum_mul_left _ _ (5 ^ n)), intFinSum_mul_left]),
        intFinSum_mul_left]
  congr 1
  rw [intFinSum_congr (5 ^ n) (fun h _ => W_spec_eq_parallelogram_sum n f h (M h)), intFinSum_swap]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  rw [intFinSum_swap]
  conv => rhs; rw [intFinSum_swap]
  rw [← intFinSum_f5_translate
        (fun x2 => intFinSum (fun x1 =>
          (f x * f x1 * f x2 * f (f5Sub n (f5Add n x x1) x2)) *
          cTrace (cMul (zetaPow (Q x + Q x1)) (cConj (zetaPow (Q x2 + Q (f5Sub n (f5Add n x x1) x2)))))) (5 ^ n))
        n x]
  apply intFinSum_congr (5 ^ n)
  intro d hd
  rw [← intFinSum_f5_translate
        (fun x1 =>
          (f x * f x1 * f (f5Add n d x) * f (f5Sub n (f5Add n x x1) (f5Add n d x))) *
          cTrace (cMul (zetaPow (Q x + Q x1)) (cConj (zetaPow (Q (f5Add n d x) + Q (f5Sub n (f5Add n x x1) (f5Add n d x)))))))
        n (f5Add n x d)]
  apply intFinSum_congr (5 ^ n)
  intro h hh
  have e1 : f5Add n d x = f5Add n x d := f5Add_comm n d x
  have e2 : f5Add n h (f5Add n x d) = f5Add n (f5Add n x d) h := f5Add_comm n h (f5Add n x d)
  have e3 : f5Sub n (f5Add n x (f5Add n h (f5Add n x d))) (f5Add n d x) = f5Add n x h := by
    rw [e2, e1]
    unfold f5Sub
    rw [f5Add_comm n (f5Add n x d) h, ← f5Add_assoc n x h (f5Add n x d), f5Add_assoc,
        f5Add_neg_self, f5Add_zero_right n _ (f5Add_lt n x h)]
  rw [e3, e1, e2]
  have hz : cMul (zetaPow (Q x + Q (f5Add n (f5Add n x d) h)))
                 (cConj (zetaPow (Q (f5Add n x d) + Q (f5Add n x h)))) =
            zetaPow (f5Dot n (M h) d) := by
    rw [cConj_zetaPow, zetaPow_mul]
    unfold zetaPow
    have hd2 := hderiv2 x h d hx hh hd
    rw [Nat.add_comm (Q x) (Q (f5Add n (f5Add n x d) h)),
        Nat.add_comm (Q (f5Add n x d)) (Q (f5Add n x h))]
    rw [Nat.add_mod (_ + _), hd2, ← Nat.add_mod]
    have hre : (Q (f5Add n x h) + Q (f5Add n x d) + f5Dot n (M h) d +
                (5 - (Q (f5Add n x h) + Q (f5Add n x d)) % 5)) % 5 = f5Dot n (M h) d % 5 := by
      omega
    rw [hre]
  rw [hz]
  grind

def L2_f5 (n : Nat) (f : Nat → Int) : Int := intFinSum (fun x => f x * f x) (5 ^ n)

/-- Exact `Z[ζ_5]` `L^2` Parseval for quadratic-modulated `f · ζ_5^{Q}`:
    `∑_{ℓ < 5^n} gnorm (quadMixedDFT n f Q ℓ) = 4 * 5^n * L2_f5 n f`. -/
theorem quadMixedDFT_parseval_exact (n : Nat) (f : Nat → Int) (Q : Nat → Nat) :
    intFinSum (fun l => gnorm (quadMixedDFT n f Q l)) (5 ^ n) =
    4 * ((5 ^ n : Nat) : Int) * L2_f5 n f := by
  have hpt : ∀ l, gnorm (quadMixedDFT n f Q l) =
      intFinSum (fun x => intFinSum (fun y =>
        (f x * f y) *
        cTrace (cMul (cMul (zetaPow (Q x)) (cConj (zetaPow (Q y))))
                     (zetaPow (f5Dot n (f5Sub n x y) l)))) (5 ^ n)) (5 ^ n) := by
    intro l
    unfold gnorm quadMixedDFT
    rw [cycFinSum_conj, ← cycFinSum_mul_right, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro x _
    rw [← cycFinSum_mul_left, cycFinSum_trace]
    apply intFinSum_congr (5 ^ n); intro y _
    rw [cConj_scale, cMul_scale_left, cMul_scale_right, cTrace_scale, cTrace_scale]
    have hcz : cConj (zetaPow (Q y + f5Dot n l y)) =
               cMul (cConj (zetaPow (Q y))) (cConj (zetaPow (f5Dot n l y))) := by
      rw [← zetaPow_mul]
      cases zetaPow (Q y); cases zetaPow (f5Dot n l y)
      simp [cConj, cMul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
    rw [← zetaPow_mul (Q x), hcz, zetaPow_dot_neg]
    have h4 : ∀ a b c d : Cyc5, cMul (cMul a b) (cMul c d) = cMul (cMul a c) (cMul b d) := fun a b c d => by
      rw [cMul_assoc, ← cMul_assoc b c d, cMul_comm b c, cMul_assoc c b d, ← cMul_assoc]
    rw [h4, zetaPow_mul]
    unfold zetaPow
    have hxy : (f5Dot n l x + f5Dot n (f5Neg n l) y) % 5 = f5Dot n (f5Sub n x y) l % 5 := by
      rw [f5Dot_neg_swap, ← f5Dot_add_right, f5Dot_comm]
      unfold f5Sub
      have hlt : f5Dot n (f5Add n x (f5Neg n y)) l < 5 := by
        cases n with
        | zero => simp [f5Dot]
        | succ m => simp only [f5Dot]; exact Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt hlt]
    rw [hxy]
    grind
  unfold L2_f5
  rw [intFinSum_congr (5 ^ n) (fun l _ => hpt l), intFinSum_swap, ← intFinSum_mul_left]
  apply intFinSum_congr (5 ^ n)
  intro x hx
  rw [intFinSum_swap]
  have hy_eval : ∀ y, y < 5 ^ n →
      intFinSum (fun l =>
        (f x * f y) *
        cTrace (cMul (cMul (zetaPow (Q x)) (cConj (zetaPow (Q y))))
                     (zetaPow (f5Dot n (f5Sub n x y) l)))) (5 ^ n) =
      if y = x then (4 * ((5 ^ n : Nat) : Int)) * (f x * f x) else 0 := by
    intro y hy
    rw [intFinSum_mul_left, ← cycFinSum_trace, cycFinSum_mul_left,
        f5_char_orthog_trace _ n (f5Sub n x y) (f5Add_lt n _ _)]
    have hiff : f5Sub n x y = 0 ↔ y = x := by
      constructor
      · intro h0
        have hcan := f5Sub_add_cancel n x y hx
        rw [h0, f5Add_comm, f5Add_zero_right n y hy] at hcan
        exact hcan
      · intro he
        subst y
        exact f5Sub_self n x
    by_cases he : y = x
    · subst y
      simp only [hiff.mpr rfl, ite_true]
      have h1 : cTrace (cMul (zetaPow (Q x)) (cConj (zetaPow (Q x)))) = 4 := by
        unfold zetaPow
        have hlt := Nat.mod_lt (Q x) (by omega : 0 < 5)
        match hQ : Q x % 5 with
        | 0 | 1 | 2 | 3 | 4 => simp [cConj, cMul, cTrace]
        | _ + 5 => omega
      rw [h1]
      grind
    · have hne : f5Sub n x y ≠ 0 := fun h0 => he (hiff.mp h0)
      simp [he, hne]
  rw [intFinSum_congr (5 ^ n) hy_eval, intFinSum_indicator (fun _ => _) x (5 ^ n) hx]

/-- **MAIN THEOREM 5 (COLLECTIVE MIXED LINEAR-QUADRATIC SPECTRUM EXTRACTION FROM `B`-ORTHOGONAL PARALLELOGRAMS)**:
    For ANY `d2`-dim quadratic family `Q : Nat → Nat → Nat` with bilinear map `B` and adjoint derivatives `M`,
    if `M_max c` bounds `gnorm (quadMixedDFT n f (Q c) ℓ)` for all `ℓ < 5^n`, then:
      `2 * 5^{d2} * ∑_{x, h, d : B(h, d) = 0} C_f(x, h, d) <= L2_f5 n f * ∑_{c < 5^{d2}} M_max c`. -/
theorem m03_bilinear_ortho_forces_collective_mixed_linquad_corr (n d2 : Nat) (f : Nat → Int)
    (B : Nat → Nat → Nat) (Q M : Nat → Nat → Nat) (M_max : Nat → Int)
    (hB_lt : ∀ h d, h < 5 ^ n → d < 5 ^ n → B h d < 5 ^ d2)
    (hadj : ∀ c h d, c < 5 ^ d2 → h < 5 ^ n → d < 5 ^ n → f5Dot n (M c h) d = f5Dot d2 c (B h d))
    (hderiv2 : ∀ c x h d, c < 5 ^ d2 → x < 5 ^ n → h < 5 ^ n → d < 5 ^ n →
      (Q c (f5Add n (f5Add n x d) h) + Q c x) % 5 =
      (Q c (f5Add n x h) + Q c (f5Add n x d) + f5Dot n (M c h) d) % 5)
    (hM_ub : ∀ c l, c < 5 ^ d2 → l < 5 ^ n → gnorm (quadMixedDFT n f (Q c) l) <= M_max c) :
    2 * ((5 ^ d2 : Nat) : Int) *
      intFinSum (fun h => intFinSum (fun d => intFinSum (fun x =>
        if B h d = 0 then f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h) else 0)
        (5 ^ n)) (5 ^ n)) (5 ^ n) <=
    L2_f5 n f * intFinSum M_max (5 ^ d2) := by
  let N : Int := ((5 ^ n : Nat) : Int)
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hstep_c : ∀ c, c < 5 ^ d2 →
      intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n) <= 2 * L2_f5 n f * M_max c := by
    intro c hc
    have h4 := m03_symmetric_quad_u2_parseval_exact n f (Q c) (M c)
      (fun x h d hx hh hd => hderiv2 c x h d hc hx hh hd)
    have hp := quadMixedDFT_parseval_exact n f (Q c)
    have h2u : 2 * intFinSum (fun l => gnorm (cMul (quadMixedDFT n f (Q c) l) (cConj (quadMixedDFT n f (Q c) l)))) (5 ^ n) <=
               M_max c * intFinSum (fun l => gnorm (quadMixedDFT n f (Q c) l)) (5 ^ n) := by
      rw [← intFinSum_mul_left, ← intFinSum_mul_left]
      apply intFinSum_mono (5 ^ n)
      intro l hl
      have hlb := cyc5_gnorm_sq_lb (quadMixedDFT n f (Q c) l)
      have hub := Int.mul_le_mul_of_nonneg_right (hM_ub c l hc hl) (gnorm_nonneg (quadMixedDFT n f (Q c) l))
      exact Int.le_trans hlb hub
    rw [← h4, hp] at h2u
    have hlhs : 2 * (N * intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n)) =
                (2 * N) * intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n) := by grind
    have hrhs : M_max c * (4 * N * L2_f5 n f) = (2 * N) * (2 * L2_f5 n f * M_max c) := by grind
    have hcomb : (2 * N) * intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n) <=
                 (2 * N) * (2 * L2_f5 n f * M_max c) := by
      rw [← hlhs, ← hrhs]
      exact h2u
    by_cases hle : intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n) <= 2 * L2_f5 n f * M_max c
    · exact hle
    · exfalso
      have hlt := Int.mul_lt_mul_of_pos_left
        (by omega : 2 * L2_f5 n f * M_max c < intFinSum (fun h => W_spec n f h (M c h)) (5 ^ n))
        (by omega : 0 < 2 * N)
      omega
  have hsum := intFinSum_mono (5 ^ d2) hstep_c
  rw [intFinSum_mul_left, m03_bilinear_ortho_parallelogram_identity n d2 f B M hB_lt hadj] at hsum
  let P := intFinSum (fun h => intFinSum (fun d => intFinSum (fun x =>
    if B h d = 0 then f x * f (f5Add n x h) * f (f5Add n x d) * f (f5Add n (f5Add n x d) h) else 0)
    (5 ^ n)) (5 ^ n)) (5 ^ n)
  have h1 : 4 * ((5 ^ d2 : Nat) : Int) * P = 2 * (2 * ((5 ^ d2 : Nat) : Int) * P) := by grind
  have h2 : 2 * L2_f5 n f * intFinSum M_max (5 ^ d2) = 2 * (L2_f5 n f * intFinSum M_max (5 ^ d2)) := by grind
  change 2 * ((5 ^ d2 : Nat) : Int) * P <= L2_f5 n f * intFinSum M_max (5 ^ d2)
  change 4 * ((5 ^ d2 : Nat) : Int) * P <= 2 * L2_f5 n f * intFinSum M_max (5 ^ d2) at hsum
  omega

/-! ### Part 4: Supplementary Non-Vacuity & Exact Concrete/All-Dimension Witnesses -/

theorem intFinSum_nonneg {f : Nat → Int} (k : Nat) (h : ∀ i, i < k → 0 <= f i) :
    0 <= intFinSum f k := by
  have h1 := intFinSum_mono k h
  rw [intFinSum_zero] at h1
  exact h1

theorem intFinSum_le_single {f : Nat → Int} (x0 : Nat) :
    ∀ M, x0 < M → (∀ i, i < M → 0 <= f i) → f x0 <= intFinSum f M := by
  intro M hx0 hnn
  have hmono : intFinSum (fun i => if i = x0 then f i else 0) M <= intFinSum f M := by
    apply intFinSum_mono M
    intro i hi
    by_cases he : i = x0
    · simp [he]
    · simp [he, hnn i hi]
  rw [intFinSum_indicator f x0 M hx0] at hmono
  exact hmono

/-- Every individual frequency `gnorm (quadMixedDFT n f Q l)` is bounded above by the exact
    `L^2` Parseval total `4 * 5^n * L2_f5 n f`. -/
theorem gnorm_quadMixedDFT_le_parseval (n : Nat) (f : Nat → Int) (Q : Nat → Nat) (l : Nat)
    (hl : l < 5 ^ n) :
    gnorm (quadMixedDFT n f Q l) <= 4 * ((5 ^ n : Nat) : Int) * L2_f5 n f := by
  rw [← quadMixedDFT_parseval_exact n f Q]
  exact intFinSum_le_single l (5 ^ n) hl (fun _ _ => gnorm_nonneg _)

/-- Coordinatewise scalar multiplication on `F_5^n`. -/
def f5Scale : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, x => ((c % 5) * (x % 5)) % 5 + 5 * f5Scale n c (x / 5)

theorem f5Scale_lt : ∀ n c x, f5Scale n c x < 5 ^ n
  | 0, _, _ => by simp [f5Scale]
  | n + 1, c, x => by
    simp only [f5Scale]
    rw [Nat.pow_succ, Nat.mul_comm]
    have h0 := Nat.mod_lt ((c % 5) * (x % 5)) (by omega : 0 < 5)
    have ih := f5Scale_lt n c (x / 5)
    have hmul := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hmul
    omega

private theorem nat_mul_mod5_left (a b : Nat) : (a % 5 * b) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_mul_mod5_right (a b : Nat) : (a * (b % 5)) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_add_mod5_left (a b : Nat) : (a % 5 + b) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem nat_add_mod5_right (a b : Nat) : (a + b % 5) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem f5Dot_scale_left : ∀ n c x y, f5Dot n (f5Scale n c x) y = (c * f5Dot n x y) % 5
  | 0, _, _, _ => by simp [f5Dot]
  | n + 1, c, x, y => by
    simp only [f5Dot, f5Scale]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    rw [f5Dot_scale_left n c (x / 5) (y / 5)]
    rw [nat_add_mod5_right, Nat.add_mod, nat_mul_mod5_left, Nat.mul_assoc, nat_mul_mod5_left,
        ← Nat.add_mod, nat_mul_mod5_right]
    congr 1
    grind

private theorem nat_add3_mod5 (a b c : Nat) :
    (a % 5 + b % 5 + c % 5) % 5 = (a + b + c) % 5 := by omega

/-- Exact second-difference identity for the standard quadratic form `x ↦ ⟨x, x⟩ (mod 5)` on `F_5^n`. -/
theorem f5Dot_self_second_diff (n x h d : Nat) :
    (f5Dot n (f5Add n (f5Add n x d) h) (f5Add n (f5Add n x d) h) + f5Dot n x x) % 5 =
    (f5Dot n (f5Add n x h) (f5Add n x h) + f5Dot n (f5Add n x d) (f5Add n x d) +
     2 * f5Dot n h d) % 5 := by
  have hsq : ∀ u v, f5Dot n (f5Add n u v) (f5Add n u v) =
      (f5Dot n u u + 2 * f5Dot n u v + f5Dot n v v) % 5 := by
    intro u v
    rw [f5Dot_add_left, f5Dot_add_right, f5Dot_add_right, f5Dot_comm n v u]
    rw [nat_add_mod5_left, nat_add_mod5_right]
    congr 1
    omega
  rw [hsq (f5Add n x d) h, hsq x h, hsq x d, f5Dot_add_left, f5Dot_comm n d h]
  omega

/-- **Non-Vacuity of Main Theorem 2 (Asymmetric Adjoint Pair on `F_5^2`)**:
    Constructs a genuinely asymmetric linear map `M(x0, x1) = (x1, 0)` and its distinct
    transpose `MT(x0, x1) = (0, x0)` satisfying all hypotheses of
    `m03_transpose_graph_duality_exact` with `M 1 ≠ MT 1`. -/
theorem nonvacuity_m03_transpose_graph_duality_asymmetric :
    ∃ (M MT : Nat → Nat),
      (∀ h, h < 5 ^ 2 → M h < 5 ^ 2) ∧
      (∀ b, b < 5 ^ 2 → MT b < 5 ^ 2) ∧
      (∀ h b, h < 5 ^ 2 → b < 5 ^ 2 → f5Dot 2 (M h) b = f5Dot 2 h (MT b)) ∧
      M 1 ≠ MT 1 := by
  refine ⟨fun h => (h / 5) % 5, fun b => 5 * (b % 5), ?_, ?_, ?_, ?_⟩
  · intro h _; dsimp only; omega
  · intro b _; dsimp only; omega
  · intro h b _ _
    simp only [f5Dot]
    have hm1 : (5 * (b % 5)) % 5 = 0 := by omega
    have hd1 : (5 * (b % 5)) / 5 = b % 5 := by omega
    have hm2 : ((h / 5) % 5) % 5 = (h / 5) % 5 := Nat.mod_mod _ _
    have hd2 : ((h / 5) % 5) / 5 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by omega))
    rw [hm1, hd1, hm2, hd2]
    simp [Nat.mul_comm]
  · decide

/-- **All-Dimension Non-Vacuity of Main Theorems 3, 4 & 5**:
    For EVERY dimension `n : Nat` and EVERY `f : Nat → Int` (at `d2 = 1`), the standard
    quadratic family `Q c x = (c * ⟨x, x⟩) % 5`, bilinear form `B h d = (2 * ⟨h, d⟩) % 5`,
    adjoint family `M c h = f5Scale n (2 * c) h`, and Parseval ceiling `M_max _ = 4 * 5^n * L2_f5 n f`
    simultaneously satisfy every hypothesis of `m03_bilinear_ortho_parallelogram_identity`,
    `m03_symmetric_quad_u2_parseval_exact`, and
    `m03_bilinear_ortho_forces_collective_mixed_linquad_corr`. -/
theorem nonvacuity_m03_bilinear_ortho_and_collective_extraction (n : Nat) (f : Nat → Int) :
    ∃ (B : Nat → Nat → Nat) (Q M : Nat → Nat → Nat) (M_max : Nat → Int),
      (∀ h d, h < 5 ^ n → d < 5 ^ n → B h d < 5 ^ 1) ∧
      (∀ c h d, c < 5 ^ 1 → h < 5 ^ n → d < 5 ^ n → f5Dot n (M c h) d = f5Dot 1 c (B h d)) ∧
      (∀ c x h d, c < 5 ^ 1 → x < 5 ^ n → h < 5 ^ n → d < 5 ^ n →
        (Q c (f5Add n (f5Add n x d) h) + Q c x) % 5 =
        (Q c (f5Add n x h) + Q c (f5Add n x d) + f5Dot n (M c h) d) % 5) ∧
      (∀ c l, c < 5 ^ 1 → l < 5 ^ n → gnorm (quadMixedDFT n f (Q c) l) <= M_max c) := by
  refine ⟨fun h d => (2 * f5Dot n h d) % 5,
          fun c x => (c * f5Dot n x x) % 5,
          fun c h => f5Scale n (2 * c) h,
          fun _ => 4 * ((5 ^ n : Nat) : Int) * L2_f5 n f,
          ?_, ?_, ?_, ?_⟩
  · intro h d _ _
    exact Nat.mod_lt _ (by omega)
  · intro c h d _ _ _
    rw [f5Dot_scale_left]
    simp only [f5Dot, Nat.add_zero]
    rw [Nat.mod_mod, nat_mul_mod5_left, nat_mul_mod5_right]
    congr 1
    grind
  · intro c x h d _ _ _ _
    rw [f5Dot_scale_left, nat_add_mod5_left, nat_add_mod5_right, nat_add3_mod5]
    have hl : c * f5Dot n (f5Add n (f5Add n x d) h) (f5Add n (f5Add n x d) h) + c * f5Dot n x x =
              c * (f5Dot n (f5Add n (f5Add n x d) h) (f5Add n (f5Add n x d) h) + f5Dot n x x) := by grind
    have hr : c * f5Dot n (f5Add n x h) (f5Add n x h) + c * f5Dot n (f5Add n x d) (f5Add n x d) +
              2 * c * f5Dot n h d =
              c * (f5Dot n (f5Add n x h) (f5Add n x h) + f5Dot n (f5Add n x d) (f5Add n x d) +
                   2 * f5Dot n h d) := by grind
    rw [hl, hr, Nat.mul_mod c, f5Dot_self_second_diff n x h d, ← Nat.mul_mod c]
  · intro c l _ hl
    exact gnorm_quadMixedDFT_le_parseval n f (fun x => (c * f5Dot n x x) % 5) l hl

/-- **Concrete Nontrivial Bilinear-Orthogonal Witness (`n = 2, d2 = 1`)**:
    Certifies that the standard quadratic family on `F_5^2` has a genuinely non-degenerate
    bilinear form (`B 1 1 = 2 ≠ 0`), admits nonzero orthogonal directions (`B 1 5 = 0`), and
    supports a nontrivial indicator `f` of the orthogonal box `{0, 1, 5, 6}` with positive `L^2`
    norm and strictly positive orthogonal parallelogram contribution. -/
theorem nonvacuity_m03_nontrivial_bilinear_ortho_witness_n2 :
    let B : Nat → Nat → Nat := fun h d => (2 * f5Dot 2 h d) % 5
    let f : Nat → Int := fun x => if x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6 then 1 else 0
    B 1 1 = 2 ∧ B 1 5 = 0 ∧
    f 0 * f (f5Add 2 0 1) * f (f5Add 2 0 5) * f (f5Add 2 (f5Add 2 0 5) 1) = 1 ∧
    L2_f5 2 f = 4 := by
  decide

end Erdos142.M03SymplecticSelfDuality
