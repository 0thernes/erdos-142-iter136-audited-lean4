set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M089 — Exact `F_5^n` Quadratic-Phase `U^2` Obstruction for 4-APs

- **Original atlas filename:** `M03_F5n_Quadratic_U2_Obstruction.lean`
- **Namespace:** `Erdos142.M03F5nQuadU2Obstruction`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves any
new asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract failed Lean 4.36.0 Core
compilation solely due to Lean 4 syntax and tactic issues: (1) semicolon-separated
fields in `structure Cyc5` (cascading into `DecidableEq` and projection failures),
(2) single-line `have ... := by omega; rw ...` tactic scoping in
`c5FinSum_base5_split`, (3) over-eager `unfold` of recursive definitions `f5Add`
and `quadSum5`, (4) missing beta-reduction in `deriv5_tensor`, unintended rewrite
target matching in `U2_cyc5_tensor`, explicit tensor-factor unification needed in
the all-`n` induction steps, and brittle `Nat.add_mod` rewrite chains in
`m03_f5n_quad_phase_exact_t4_max`. No mathematical defects were found in any of
the 30 original theorem statements. All 30 original theorems are proved verbatim
without weakening in standalone zero-import Lean 4.36.0 Core.

**Exact formal boundary:** This module formalizes Gowers's classical (1998)
quadratic-phase obstruction showing that the linear Fourier / `U^2` norm does not
control 4-term arithmetic progressions, instantiated over `F_5^n` with exact
cyclotomic arithmetic in `Z[ζ_5]` (basis `1, ζ_5, ζ_5^2, ζ_5^3`, with
`ζ_5^4 = -1 - ζ_5 - ζ_5^2 - ζ_5^3`). For all `n : Nat`, it proves exact
tensor-product multiplicativity of the unnormalized `U^2` and `U^3` sums
(`U2_cyc5_tensor`, `U3_cyc5_tensor`), exact exponential `U^2` decay
`U2_cyc5 n (quadPhase5 n) = 5^(2*n) · 1` (versus trivial maximal value
`5^(3*n) · 1`), exact 100% `U^3` maximality
`U3_cyc5 n (quadPhase5 n) = 5^(4*n) · 1`, exact 100% 4-AP multilinear form
maximality `T4_cyc5 n f f^2 f^3 f^4 = 5^(2*n) · 1`, and the all-constant
obstruction `m03_disprove_universal_u2_controls_4ap`. Thirteen supplementary
theorems verify closure/group properties of `f5Add`, exact unit modulus
`|quadPhase5k k n x|^2 = 1`, `zeta5Pow` exponent reduction mod 5, the exact
maximal benchmarks `U2_cyc5 n 1 = 5^(3*n)`, `U3_cyc5 n 1 = 5^(4*n)`,
`T4_cyc5 n 1 1 1 1 = 5^(2*n)`, and simultaneous exact `U^2` decay (`5^(2*n)`)
and `U^3` maximality (`5^(4*n)`) for all four factors `f, f^2, f^3, f^4`
(in fact every `k % 5 ≠ 0`). This module does not formalize
the general Gowers `U^3` inverse theorem, the generalized von Neumann upper bound
for 4-APs, or any upper/lower bound on `r_4(N)`.
-/

namespace Erdos142.M03F5nQuadU2Obstruction

/-! ### Part 1: Exact Cyclotomic Ring `Z[ζ_5]` & Finite Sums -/

structure Cyc5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq

def c5Zero : Cyc5 := ⟨0, 0, 0, 0⟩
def c5One : Cyc5 := ⟨1, 0, 0, 0⟩
def scalar5 (m : Int) : Cyc5 := ⟨m, 0, 0, 0⟩

def c5Add (a b : Cyc5) : Cyc5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

def c5Mul (a b : Cyc5) : Cyc5 :=
  let r0 := a.c0 * b.c0 + a.c2 * b.c3 + a.c3 * b.c2
  let r1 := a.c0 * b.c1 + a.c1 * b.c0 + a.c3 * b.c3
  let r2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let r3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let r4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  ⟨r0 - r4, r1 - r4, r2 - r4, r3 - r4⟩

def c5Conj (a : Cyc5) : Cyc5 :=
  ⟨a.c0 - a.c1, -a.c1, a.c3 - a.c1, a.c2 - a.c1⟩

def zeta5Pow (e : Nat) : Cyc5 :=
  match e % 5 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

theorem c5Add_zero (a : Cyc5) : c5Add a c5Zero = a := by
  cases a
  simp [c5Add, c5Zero]

theorem c5Zero_add (a : Cyc5) : c5Add c5Zero a = a := by
  cases a
  simp [c5Add, c5Zero]

theorem c5Add_assoc (a b c : Cyc5) : c5Add (c5Add a b) c = c5Add a (c5Add b c) := by
  cases a
  cases b
  cases c
  simp [c5Add, Int.add_assoc]

theorem c5Mul_zero (a : Cyc5) : c5Mul a c5Zero = c5Zero := by
  cases a
  simp [c5Mul, c5Zero]

theorem c5Zero_mul (a : Cyc5) : c5Mul c5Zero a = c5Zero := by
  cases a
  simp [c5Mul, c5Zero]

theorem c5One_mul (a : Cyc5) : c5Mul c5One a = a := by
  cases a
  simp [c5Mul, c5One]

theorem c5Mul_add_left (a b c : Cyc5) : c5Mul a (c5Add b c) = c5Add (c5Mul a b) (c5Mul a c) := by
  cases a
  cases b
  cases c
  simp [c5Mul, c5Add]
  grind

theorem c5Mul_add_right (a b c : Cyc5) : c5Mul (c5Add a b) c = c5Add (c5Mul a c) (c5Mul b c) := by
  cases a
  cases b
  cases c
  simp [c5Mul, c5Add]
  grind

theorem c5Mul_assoc (a b c : Cyc5) : c5Mul (c5Mul a b) c = c5Mul a (c5Mul b c) := by
  cases a
  cases b
  cases c
  simp [c5Mul]
  grind

theorem c5Mul_comm (a b : Cyc5) : c5Mul a b = c5Mul b a := by
  cases a
  cases b
  simp [c5Mul]
  grind

theorem c5Conj_mul (a b : Cyc5) : c5Conj (c5Mul a b) = c5Mul (c5Conj a) (c5Conj b) := by
  cases a
  cases b
  simp [c5Conj, c5Mul]
  grind

theorem scalar5_mul (m n : Int) : c5Mul (scalar5 m) (scalar5 n) = scalar5 (m * n) := by
  simp [scalar5, c5Mul]

theorem scalar5_add (m n : Int) : c5Add (scalar5 m) (scalar5 n) = scalar5 (m + n) := by
  simp [scalar5, c5Add]

theorem zeta5Pow_add (a b : Nat) : c5Mul (zeta5Pow a) (zeta5Pow b) = zeta5Pow (a + b) := by
  have h : ∀ x y : Fin 5, c5Mul (zeta5Pow x.val) (zeta5Pow y.val) = zeta5Pow ((x.val + y.val) % 5) := by
    decide
  have hr := h ⟨a % 5, Nat.mod_lt a (by omega)⟩ ⟨b % 5, Nat.mod_lt b (by omega)⟩
  have he : (a % 5 + b % 5) % 5 = (a + b) % 5 := (Nat.add_mod a b 5).symm
  unfold zeta5Pow at hr ⊢
  simp only [Nat.mod_mod] at hr
  rw [he] at hr
  exact hr

theorem zeta5Pow_conj (a : Nat) : c5Conj (zeta5Pow a) = zeta5Pow (5 - a % 5) := by
  have h : ∀ x : Fin 5, c5Conj (zeta5Pow x.val) = zeta5Pow (5 - x.val) := by
    decide
  have hr := h ⟨a % 5, Nat.mod_lt a (by omega)⟩
  unfold zeta5Pow at hr ⊢
  simp only [Nat.mod_mod] at hr
  exact hr

def c5FinSum (f : Nat → Cyc5) : Nat → Cyc5
  | 0 => c5Zero
  | k + 1 => c5Add (c5FinSum f k) (f k)

theorem c5FinSum_congr {f g : Nat → Cyc5} :
    ∀ k, (∀ i, i < k → f i = g i) → c5FinSum f k = c5FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c5FinSum]
    rw [c5FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c5FinSum_add (f g : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => c5Add (f i) (g i)) k = c5Add (c5FinSum f k) (c5FinSum g k)
  | 0 => by simp [c5FinSum, c5Add, c5Zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_add f g k]
    cases c5FinSum f k
    cases c5FinSum g k
    cases f k
    cases g k
    simp [c5Add]
    omega

theorem c5FinSum_mul_left (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => c5Mul c (f i)) k = c5Mul c (c5FinSum f k)
  | 0 => by simp [c5FinSum, c5Mul_zero]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_left c f k, c5Mul_add_left]

theorem c5FinSum_mul_right (c : Cyc5) (f : Nat → Cyc5) :
    ∀ k, c5FinSum (fun i => c5Mul (f i) c) k = c5Mul (c5FinSum f k) c
  | 0 => by simp [c5FinSum, c5Zero_mul]
  | k + 1 => by
    simp only [c5FinSum]
    rw [c5FinSum_mul_right c f k, c5Mul_add_right]

theorem c5FinSum_const (c : Cyc5) :
    ∀ k, c5FinSum (fun _ => c) k = c5Mul (scalar5 (k : Int)) c
  | 0 => by
    simp only [c5FinSum]
    have h0 : scalar5 ((0 : Nat) : Int) = c5Zero := rfl
    rw [h0, c5Zero_mul]
  | k + 1 => by
    simp only [c5FinSum, c5FinSum_const c k]
    have hcast : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by omega
    rw [hcast, ← scalar5_add, c5Mul_add_right, show scalar5 1 = c5One from rfl, c5One_mul]

theorem c5FinSum_base5_split (f : Nat → Cyc5) :
    ∀ m, c5FinSum f (5 * m) = c5FinSum (fun r => c5FinSum (fun q => f (r + 5 * q)) m) 5
  | 0 => by simp [c5FinSum, c5Add, c5Zero]
  | m + 1 => by
    have hsplit : ∀ k, c5FinSum f (5 * m + k) =
        c5Add (c5FinSum f (5 * m)) (c5FinSum (fun r => f (r + 5 * m)) k) := by
      intro k
      induction k with
      | zero => simp [c5FinSum, c5Add_zero]
      | succ r ihr =>
        have he : 5 * m + (r + 1) = (5 * m + r) + 1 := by omega
        rw [he]
        simp only [c5FinSum]
        rw [ihr, Nat.add_comm r (5 * m), c5Add_assoc]
    rw [Nat.mul_succ, hsplit 5, c5FinSum_base5_split f m, ← c5FinSum_add]
    apply c5FinSum_congr 5
    intro r _
    simp only [c5FinSum]

/-! ### Part 2: `F_5^n` Arithmetic, Tensor Product Quadratic Phase `ζ_5^{∑ x_i^2}`, and Exact `U^2`, `U^3`, `T_4` -/

def f5Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 5 + y % 5) % 5 + 5 * f5Add n (x / 5) (y / 5)

def quadSum5 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 5) * (x % 5) + quadSum5 n (x / 5)

def quadPhase5 (n x : Nat) : Cyc5 := zeta5Pow (quadSum5 n x)
def quadPhase5k (k n x : Nat) : Cyc5 := zeta5Pow (k * quadSum5 n x)
def deriv5 (n : Nat) (f : Nat → Cyc5) (h x : Nat) : Cyc5 := c5Mul (f x) (c5Conj (f (f5Add n x h)))

def U2_cyc5 (n : Nat) (f : Nat → Cyc5) : Cyc5 :=
  c5FinSum (fun h =>
    let s := c5FinSum (fun x => deriv5 n f h x) (5 ^ n)
    c5Mul s (c5Conj s)) (5 ^ n)

def U3_cyc5 (n : Nat) (f : Nat → Cyc5) : Cyc5 :=
  c5FinSum (fun h1 => U2_cyc5 n (deriv5 n f h1)) (5 ^ n)

def T4_cyc5 (n : Nat) (f0 f1 f2 f3 : Nat → Cyc5) : Cyc5 :=
  c5FinSum (fun x => c5FinSum (fun d =>
    let x1 := f5Add n x d
    let x2 := f5Add n x1 d
    let x3 := f5Add n x2 d
    c5Mul (c5Mul (f0 x) (f1 x1)) (c5Mul (f2 x2) (f3 x3))) (5 ^ n)) (5 ^ n)

theorem f5Add_split_coord (n r1 r2 q1 q2 : Nat) (hr1 : r1 < 5) (hr2 : r2 < 5) :
    f5Add (n + 1) (r1 + 5 * q1) (r2 + 5 * q2) = (r1 + r2) % 5 + 5 * f5Add n q1 q2 := by
  simp only [f5Add]
  have m1 : (r1 + 5 * q1) % 5 = r1 := by omega
  have d1 : (r1 + 5 * q1) / 5 = q1 := by omega
  have m2 : (r2 + 5 * q2) % 5 = r2 := by omega
  have d2 : (r2 + 5 * q2) / 5 = q2 := by omega
  rw [m1, d1, m2, d2]

theorem quadPhase5_split (n r q : Nat) (hr : r < 5) :
    quadPhase5 (n + 1) (r + 5 * q) = c5Mul (zeta5Pow (r * r)) (quadPhase5 n q) := by
  simp only [quadPhase5, quadSum5]
  have m1 : (r + 5 * q) % 5 = r := by omega
  have d1 : (r + 5 * q) / 5 = q := by omega
  rw [m1, d1, ← zeta5Pow_add]

theorem deriv5_tensor (n : Nat) (f1 fn : Nat → Cyc5) (r_h q_h r_x q_x : Nat) (hrh : r_h < 5) (hrx : r_x < 5) :
    deriv5 (n + 1) (fun u => c5Mul (f1 (u % 5)) (fn (u / 5))) (r_h + 5 * q_h) (r_x + 5 * q_x) =
    c5Mul (c5Mul (f1 r_x) (c5Conj (f1 ((r_x + r_h) % 5)))) (deriv5 n fn q_h q_x) := by
  simp only [deriv5]
  rw [f5Add_split_coord n r_x r_h q_x q_h hrx hrh]
  have m1 : (r_x + 5 * q_x) % 5 = r_x := by omega
  have d1 : (r_x + 5 * q_x) / 5 = q_x := by omega
  have m2 : ((r_x + r_h) % 5 + 5 * f5Add n q_x q_h) % 5 = (r_x + r_h) % 5 := by omega
  have d2 : ((r_x + r_h) % 5 + 5 * f5Add n q_x q_h) / 5 = f5Add n q_x q_h := by omega
  rw [m1, d1, m2, d2, c5Conj_mul]
  rw [c5Mul_assoc, ← c5Mul_assoc (fn q_x), c5Mul_comm (fn q_x), c5Mul_assoc, ← c5Mul_assoc]

/-- Exact Tensor-Product Multiplicativity of `U^2` on `F_5^{n+1}`. -/
theorem U2_cyc5_tensor (n : Nat) (f1 fn : Nat → Cyc5) :
    U2_cyc5 (n + 1) (fun u => c5Mul (f1 (u % 5)) (fn (u / 5))) =
    c5Mul (U2_cyc5 1 f1) (U2_cyc5 n fn) := by
  let g : Nat → Cyc5 := fun u => c5Mul (f1 (u % 5)) (fn (u / 5))
  have hpow : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hswap : ∀ a b c d : Cyc5,
      c5Mul (c5Mul a b) (c5Mul c d) = c5Mul (c5Mul a c) (c5Mul b d) := by
    intro a b c d
    rw [c5Mul_assoc, ← c5Mul_assoc b c d, c5Mul_comm b c, c5Mul_assoc c b d, ← c5Mul_assoc]
  have h1d : ∀ rh rx, rh < 5 → rx < 5 →
      deriv5 1 f1 rh rx = c5Mul (f1 rx) (c5Conj (f1 ((rx + rh) % 5))) := by
    intro rh rx hrh hrx
    simp only [deriv5, f5Add, Nat.mod_eq_of_lt hrx, Nat.mod_eq_of_lt hrh, Nat.mul_zero, Nat.add_zero]
  have h1 : ∀ rh, rh < 5 →
      c5FinSum (fun qh =>
        let s := c5FinSum (fun x => deriv5 (n + 1) g (rh + 5 * qh) x) (5 ^ (n + 1))
        c5Mul s (c5Conj s)) (5 ^ n) =
      c5Mul (let s1 := c5FinSum (fun rx => deriv5 1 f1 rh rx) 5
             c5Mul s1 (c5Conj s1))
            (U2_cyc5 n fn) := by
    intro rh hrh
    unfold U2_cyc5
    rw [← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro qh _
    have hs : c5FinSum (fun x => deriv5 (n + 1) g (rh + 5 * qh) x) (5 ^ (n + 1)) =
              c5Mul (c5FinSum (fun rx => deriv5 1 f1 rh rx) 5)
                    (c5FinSum (fun qx => deriv5 n fn qh qx) (5 ^ n)) := by
      rw [hpow, c5FinSum_base5_split]
      have hx : ∀ rx, rx < 5 →
          c5FinSum (fun qx => deriv5 (n + 1) g (rh + 5 * qh) (rx + 5 * qx)) (5 ^ n) =
          c5Mul (deriv5 1 f1 rh rx) (c5FinSum (fun qx => deriv5 n fn qh qx) (5 ^ n)) := by
        intro rx hrx
        rw [← c5FinSum_mul_left]
        apply c5FinSum_congr (5 ^ n)
        intro qx _
        rw [h1d rh rx hrh hrx]
        exact deriv5_tensor n f1 fn rh qh rx qx hrh hrx
      rw [c5FinSum_congr 5 hx, c5FinSum_mul_right]
    dsimp only
    rw [hs, c5Conj_mul]
    exact hswap _ _ _ _
  calc U2_cyc5 (n + 1) g
      = c5FinSum (fun h =>
          let s := c5FinSum (fun x => deriv5 (n + 1) g h x) (5 ^ (n + 1))
          c5Mul s (c5Conj s)) (5 * 5 ^ n) :=
        congrArg (c5FinSum (fun h =>
          let s := c5FinSum (fun x => deriv5 (n + 1) g h x) (5 ^ (n + 1))
          c5Mul s (c5Conj s))) hpow
    _ = c5FinSum (fun rh =>
          c5FinSum (fun qh =>
            let s := c5FinSum (fun x => deriv5 (n + 1) g (rh + 5 * qh) x) (5 ^ (n + 1))
            c5Mul s (c5Conj s)) (5 ^ n)) 5 :=
        c5FinSum_base5_split _ (5 ^ n)
    _ = c5FinSum (fun rh =>
          c5Mul (let s1 := c5FinSum (fun rx => deriv5 1 f1 rh rx) 5
                 c5Mul s1 (c5Conj s1))
                (U2_cyc5 n fn)) 5 :=
        c5FinSum_congr 5 h1
    _ = c5Mul (c5FinSum (fun rh =>
          let s1 := c5FinSum (fun rx => deriv5 1 f1 rh rx) 5
          c5Mul s1 (c5Conj s1)) 5) (U2_cyc5 n fn) :=
        c5FinSum_mul_right _ _ 5
    _ = c5Mul (U2_cyc5 1 f1) (U2_cyc5 n fn) := rfl

/-- Exact Tensor-Product Multiplicativity of `U^3` on `F_5^{n+1}`. -/
theorem U3_cyc5_tensor (n : Nat) (f1 fn : Nat → Cyc5) :
    U3_cyc5 (n + 1) (fun u => c5Mul (f1 (u % 5)) (fn (u / 5))) =
    c5Mul (U3_cyc5 1 f1) (U3_cyc5 n fn) := by
  have hpow : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold U3_cyc5
  rw [hpow, c5FinSum_base5_split]
  have h1 : ∀ rh, rh < 5 →
      c5FinSum (fun qh => U2_cyc5 (n + 1) (deriv5 (n + 1) (fun u => c5Mul (f1 (u % 5)) (fn (u / 5))) (rh + 5 * qh))) (5 ^ n) =
      c5Mul (U2_cyc5 1 (deriv5 1 f1 rh)) (c5FinSum (fun qh => U2_cyc5 n (deriv5 n fn qh)) (5 ^ n)) := by
    intro rh hrh
    rw [← c5FinSum_mul_left]
    apply c5FinSum_congr (5 ^ n)
    intro qh _
    have hfun : deriv5 (n + 1) (fun u => c5Mul (f1 (u % 5)) (fn (u / 5))) (rh + 5 * qh) =
                (fun u => c5Mul (deriv5 1 f1 rh (u % 5)) (deriv5 n fn qh (u / 5))) := by
      funext u
      have hu : u = u % 5 + 5 * (u / 5) := by omega
      conv => lhs; rw [hu]
      rw [deriv5_tensor n f1 fn rh qh (u % 5) (u / 5) hrh (Nat.mod_lt u (by omega))]
      congr 1
      simp only [deriv5, f5Add, Nat.mod_mod, Nat.mod_eq_of_lt hrh, Nat.mul_zero, Nat.add_zero]
    rw [hfun, U2_cyc5_tensor]
  rw [c5FinSum_congr 5 h1, c5FinSum_mul_right]

/-- **MAIN M03 THEOREM 1 (EXACT ALL-`n` `U^2` EXPONENTIAL DECAY ON `F_5^n`: `U^2(ζ_5^{∑ x_i^2}) = 5^{2n} · 1`)**: -/
theorem m03_f5n_quad_phase_exact_u2_decay :
    ∀ n, U2_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int)
  | 0 => by
    unfold U2_cyc5 deriv5 quadPhase5 quadSum5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, zeta5Pow, scalar5, c5Zero]
  | n + 1 => by
    have h1d : U2_cyc5 1 (fun x => zeta5Pow (x * x)) = scalar5 25 := by decide
    have hfun : quadPhase5 (n + 1) =
        (fun u => c5Mul ((fun x => zeta5Pow (x * x)) (u % 5)) (quadPhase5 n (u / 5))) := by
      funext u
      simp only [quadPhase5, quadSum5]
      rw [← zeta5Pow_add]
    rw [hfun, U2_cyc5_tensor n (fun x => zeta5Pow (x * x)) (quadPhase5 n), h1d,
        m03_f5n_quad_phase_exact_u2_decay n, scalar5_mul]
    congr 1
    have he : 5 ^ (2 * (n + 1)) = 25 * 5 ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.pow_add]
      omega
    rw [he]
    have hcast : ((25 * 5 ^ (2 * n) : Nat) : Int) = 25 * ((5 ^ (2 * n) : Nat) : Int) := by
      exact Int.natCast_mul 25 (5 ^ (2 * n))
    rw [hcast]

/-- **MAIN M03 THEOREM 2 (EXACT ALL-`n` `U^3` 100% MAXIMALITY ON `F_5^n`: `U^3(ζ_5^{∑ x_i^2}) = 5^{4n} · 1`)**: -/
theorem m03_f5n_quad_phase_exact_u3_max :
    ∀ n, U3_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (4 * n) : Nat) : Int)
  | 0 => by
    unfold U3_cyc5 U2_cyc5 deriv5 quadPhase5 quadSum5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, zeta5Pow, scalar5, c5Zero]
  | n + 1 => by
    have h1d : U3_cyc5 1 (fun x => zeta5Pow (x * x)) = scalar5 625 := by decide
    have hfun : quadPhase5 (n + 1) =
        (fun u => c5Mul ((fun x => zeta5Pow (x * x)) (u % 5)) (quadPhase5 n (u / 5))) := by
      funext u
      simp only [quadPhase5, quadSum5]
      rw [← zeta5Pow_add]
    rw [hfun, U3_cyc5_tensor n (fun x => zeta5Pow (x * x)) (quadPhase5 n), h1d,
        m03_f5n_quad_phase_exact_u3_max n, scalar5_mul]
    congr 1
    have he : 5 ^ (4 * (n + 1)) = 625 * 5 ^ (4 * n) := by
      rw [show 4 * (n + 1) = 4 * n + 4 by omega, Nat.pow_add]
      omega
    rw [he]
    have hcast : ((625 * 5 ^ (4 * n) : Nat) : Int) = 625 * ((5 ^ (4 * n) : Nat) : Int) := by
      exact Int.natCast_mul 625 (5 ^ (4 * n))
    rw [hcast]

/-- **MAIN M03 THEOREM 3 (EXACT ALL-`n` 4-AP `T_4` 100% MAXIMALITY: `T_4(f, f^2, f^3, f^4) = 5^{2n} · 1`)**:
    Because `x^2 + 2(x+d)^2 + 3(x+2d)^2 + 4(x+3d)^2 ≡ 0 (mod 5)` coordinatewise for EVERY `(x, d) ∈ F_5^n × F_5^n`. -/
theorem m03_f5n_quad_phase_exact_t4_max :
    ∀ n, T4_cyc5 n (quadPhase5 n) (quadPhase5k 2 n) (quadPhase5k 3 n) (quadPhase5k 4 n) =
         scalar5 ((5 ^ (2 * n) : Nat) : Int) := by
  intro n
  unfold T4_cyc5
  have h1d_zero : ∀ a b : Nat,
      (a * a + 2 * (((a + b) % 5) * ((a + b) % 5)) +
       3 * (((a + b + b) % 5) * ((a + b + b) % 5)) +
       4 * (((a + b + b + b) % 5) * ((a + b + b + b) % 5))) % 5 = 0 := by
    intro a b
    have hf : ∀ x y : Fin 5,
        (x.val * x.val + 2 * (((x.val + y.val) % 5) * ((x.val + y.val) % 5)) +
         3 * (((x.val + y.val + y.val) % 5) * ((x.val + y.val + y.val) % 5)) +
         4 * (((x.val + y.val + y.val + y.val) % 5) * ((x.val + y.val + y.val + y.val) % 5))) % 5 = 0 := by
      decide
    have hr := hf ⟨a % 5, Nat.mod_lt a (by omega)⟩ ⟨b % 5, Nat.mod_lt b (by omega)⟩
    have e1 : (a + b) % 5 = (a % 5 + b % 5) % 5 := by omega
    have e2 : (a + b + b) % 5 = (a % 5 + b % 5 + b % 5) % 5 := by omega
    have e3 : (a + b + b + b) % 5 = (a % 5 + b % 5 + b % 5 + b % 5) % 5 := by omega
    have hsq : (a * a) % 5 = ((a % 5) * (a % 5)) % 5 := Nat.mul_mod a a 5
    rw [e1, e2, e3]
    let S := 2 * ((a % 5 + b % 5) % 5 * ((a % 5 + b % 5) % 5)) +
             3 * ((a % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5) % 5)) +
             4 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5))
    have hre1 : a * a + 2 * ((a % 5 + b % 5) % 5 * ((a % 5 + b % 5) % 5)) +
                3 * ((a % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5) % 5)) +
                4 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5)) =
                a * a + S := by omega
    have hre2 : a % 5 * (a % 5) + 2 * ((a % 5 + b % 5) % 5 * ((a % 5 + b % 5) % 5)) +
                3 * ((a % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5) % 5)) +
                4 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5 * ((a % 5 + b % 5 + b % 5 + b % 5) % 5)) =
                a % 5 * (a % 5) + S := by omega
    rw [hre1, Nat.add_mod, hsq, ← Nat.add_mod]
    dsimp only at hr
    rw [hre2] at hr
    exact hr
  have hf5_mod : ∀ q u v, f5Add (q + 1) u v % 5 = (u + v) % 5 := by
    intro q u v
    simp only [f5Add]
    omega
  have hf5_div : ∀ q u v, f5Add (q + 1) u v / 5 = f5Add q (u / 5) (v / 5) := by
    intro q u v
    simp only [f5Add]
    omega
  have hnd_zero : ∀ m x d,
      (quadSum5 m x + 2 * quadSum5 m (f5Add m x d) + 3 * quadSum5 m (f5Add m (f5Add m x d) d) +
       4 * quadSum5 m (f5Add m (f5Add m (f5Add m x d) d) d)) % 5 = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simp [quadSum5]
    | succ q ih =>
      intro x d
      let x1 := f5Add (q + 1) x d
      let x2 := f5Add (q + 1) x1 d
      let x3 := f5Add (q + 1) x2 d
      have hm1 : x1 % 5 = (x + d) % 5 := hf5_mod q x d
      have hd1 : x1 / 5 = f5Add q (x / 5) (d / 5) := hf5_div q x d
      have hm2 : x2 % 5 = (x + d + d) % 5 := by
        have h := hf5_mod q x1 d
        omega
      have hd2 : x2 / 5 = f5Add q (f5Add q (x / 5) (d / 5)) (d / 5) := by
        rw [hf5_div q x1 d, hd1]
      have hm3 : x3 % 5 = (x + d + d + d) % 5 := by
        have h := hf5_mod q x2 d
        omega
      have hd3 : x3 / 5 = f5Add q (f5Add q (f5Add q (x / 5) (d / 5)) (d / 5)) (d / 5) := by
        rw [hf5_div q x2 d, hd2]
      change (quadSum5 (q + 1) x + 2 * quadSum5 (q + 1) x1 + 3 * quadSum5 (q + 1) x2 +
              4 * quadSum5 (q + 1) x3) % 5 = 0
      simp only [quadSum5]
      rw [hm1, hd1, hm2, hd2, hm3, hd3]
      have h0 := h1d_zero x d
      have htail := ih (x / 5) (d / 5)
      have hsplit :
          (x % 5 * (x % 5) + quadSum5 q (x / 5) +
           2 * ((x + d) % 5 * ((x + d) % 5) + quadSum5 q (f5Add q (x / 5) (d / 5))) +
           3 * ((x + d + d) % 5 * ((x + d + d) % 5) + quadSum5 q (f5Add q (f5Add q (x / 5) (d / 5)) (d / 5))) +
           4 * ((x + d + d + d) % 5 * ((x + d + d + d) % 5) + quadSum5 q (f5Add q (f5Add q (f5Add q (x / 5) (d / 5)) (d / 5)) (d / 5)))) =
          (x % 5 * (x % 5) + 2 * ((x + d) % 5 * ((x + d) % 5)) +
           3 * ((x + d + d) % 5 * ((x + d + d) % 5)) +
           4 * ((x + d + d + d) % 5 * ((x + d + d + d) % 5))) +
          (quadSum5 q (x / 5) + 2 * quadSum5 q (f5Add q (x / 5) (d / 5)) +
           3 * quadSum5 q (f5Add q (f5Add q (x / 5) (d / 5)) (d / 5)) +
           4 * quadSum5 q (f5Add q (f5Add q (f5Add q (x / 5) (d / 5)) (d / 5)) (d / 5))) := by
        grind
      rw [hsplit, Nat.add_mod, htail, Nat.add_zero, Nat.mod_mod]
      have hx_sq : (x % 5 * (x % 5)) % 5 = (x * x) % 5 := (Nat.mul_mod x x 5).symm
      let T := 2 * ((x + d) % 5 * ((x + d) % 5)) +
               3 * ((x + d + d) % 5 * ((x + d + d) % 5)) +
               4 * ((x + d + d + d) % 5 * ((x + d + d + d) % 5))
      have hr1 : x % 5 * (x % 5) + 2 * ((x + d) % 5 * ((x + d) % 5)) +
                 3 * ((x + d + d) % 5 * ((x + d + d) % 5)) +
                 4 * ((x + d + d + d) % 5 * ((x + d + d + d) % 5)) =
                 x % 5 * (x % 5) + T := by omega
      have hr2 : x * x + 2 * ((x + d) % 5 * ((x + d) % 5)) +
                 3 * ((x + d + d) % 5 * ((x + d + d) % 5)) +
                 4 * ((x + d + d + d) % 5 * ((x + d + d + d) % 5)) =
                 x * x + T := by omega
      rw [hr1, Nat.add_mod, hx_sq, ← Nat.add_mod]
      rw [hr2] at h0
      exact h0
  have hterm : ∀ x d, c5Mul (c5Mul (quadPhase5 n x) (quadPhase5k 2 n (f5Add n x d)))
      (c5Mul (quadPhase5k 3 n (f5Add n (f5Add n x d) d))
             (quadPhase5k 4 n (f5Add n (f5Add n (f5Add n x d) d) d))) = c5One := by
    intro x d
    unfold quadPhase5 quadPhase5k
    rw [zeta5Pow_add, zeta5Pow_add, zeta5Pow_add]
    unfold zeta5Pow
    rw [← Nat.add_assoc, hnd_zero n x d]
    rfl
  rw [c5FinSum_congr (5 ^ n) (fun x _ => by
        rw [c5FinSum_congr (5 ^ n) (fun d _ => hterm x d), c5FinSum_const, c5Mul_comm, c5One_mul])]
  rw [c5FinSum_const, scalar5_mul]
  congr 1
  have he : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [he]
  exact (Int.natCast_mul (5 ^ n) (5 ^ n)).symm

/-- **MAIN M03 THEOREM 4 (ALL-CONSTANT DISPROOF OF LINEAR-FOURIER / `U^2` CONTROL FOR 4-APs)**:
    For EVERY constant `C : Nat`, there EXISTS a dimension `n` where `quadPhase5 n` achieves
    100% maximal 4-AP correlation `T_4 = 5^{2n}` and 100% maximal `U^3 = 5^{4n}`, yet `C * 5^{2n} < 5^{3n}`. -/
theorem m03_disprove_universal_u2_controls_4ap (C : Nat) :
    ∃ n : Nat,
      U2_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      U3_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (4 * n) : Nat) : Int) ∧
      T4_cyc5 n (quadPhase5 n) (quadPhase5k 2 n) (quadPhase5k 3 n) (quadPhase5k 4 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      C * 5 ^ (2 * n) < 5 ^ (3 * n) := by
  refine ⟨C + 1, m03_f5n_quad_phase_exact_u2_decay (C + 1), m03_f5n_quad_phase_exact_u3_max (C + 1),
          m03_f5n_quad_phase_exact_t4_max (C + 1), ?_⟩
  have h5_gt : ∀ k, k < 5 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ q ih =>
      rw [Nat.pow_succ]
      omega
  have hlt : C < 5 ^ (C + 1) := by
    have := h5_gt (C + 1)
    omega
  have he : 5 ^ (3 * (C + 1)) = 5 ^ (C + 1) * 5 ^ (2 * (C + 1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))

/-! ### Part 3: Supplementary Closure, Unit-Modulus, Maximal-Benchmark, and All-Four-Factor Verification -/

/-- Coordinatewise `F_5^n` addition closes on `{0, ..., 5^n - 1}`. -/
theorem f5Add_lt : ∀ n x y, f5Add n x y < 5 ^ n
  | 0, _, _ => by simp [f5Add]
  | n + 1, x, y => by
    simp only [f5Add]
    have ih := f5Add_lt n (x / 5) (y / 5)
    have hpow : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Coordinatewise `F_5^n` addition is commutative. -/
theorem f5Add_comm : ∀ n x y, f5Add n x y = f5Add n y x
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [f5Add]
    rw [Nat.add_comm (x % 5) (y % 5), f5Add_comm n (x / 5) (y / 5)]

/-- Zero is a right identity for `f5Add n` on `{0, ..., 5^n - 1}`. -/
theorem f5Add_zero_right : ∀ n x, x < 5 ^ n → f5Add n x 0 = x
  | 0, x, hx => by
    simp only [f5Add]
    omega
  | n + 1, x, hx => by
    simp only [f5Add]
    have hpow : 5 ^ (n + 1) = 5 * 5 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : x / 5 < 5 ^ n := by omega
    have h0 : 0 / 5 = 0 := rfl
    rw [h0, f5Add_zero_right n (x / 5) hdiv]
    omega

/-- Every power `ζ_5^a` has exact unit modulus `ζ_5^a · conj(ζ_5^a) = 1` in `Z[ζ_5]`. -/
theorem zeta5Pow_mul_conj (a : Nat) : c5Mul (zeta5Pow a) (c5Conj (zeta5Pow a)) = c5One := by
  rw [zeta5Pow_conj, zeta5Pow_add]
  unfold zeta5Pow
  have hmod : (a + (5 - a % 5)) % 5 = 0 := by omega
  rw [hmod]
  rfl

/-- Every quadratic phase `quadPhase5k k n x = ζ_5^{k ∑ x_i^2}` has exact unit modulus. -/
theorem quadPhase5k_unit_modulus (k n x : Nat) :
    c5Mul (quadPhase5k k n x) (c5Conj (quadPhase5k k n x)) = c5One :=
  zeta5Pow_mul_conj (k * quadSum5 n x)

/-- `quadPhase5k 1 n` agrees pointwise with `quadPhase5 n`. -/
theorem quadPhase5k_one (n x : Nat) : quadPhase5k 1 n x = quadPhase5 n x := by
  simp [quadPhase5k, quadPhase5]

/-- Helper: multiplying the exponent of `zeta5Pow` depends only on `k % 5`. -/
theorem zeta5Pow_mul_mod (k m : Nat) : zeta5Pow (k * m) = zeta5Pow ((k % 5) * m) := by
  unfold zeta5Pow
  have h : (k * m) % 5 = ((k % 5) * m) % 5 := by
    rw [Nat.mul_mod k m 5, Nat.mul_mod (k % 5) m 5, Nat.mod_mod]
  rw [h]

/-- Exact maximal `U^2` benchmark for the constant-1 function: `U^2(1) = 5^{3n} · 1`. -/
theorem U2_cyc5_const_one : ∀ n, U2_cyc5 n (fun _ => c5One) = scalar5 ((5 ^ (3 * n) : Nat) : Int)
  | 0 => by
    unfold U2_cyc5 deriv5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, c5One, scalar5, c5Zero]
  | n + 1 => by
    have h1d : U2_cyc5 1 (fun _ => c5One) = scalar5 125 := by decide
    have hfun : (fun _ : Nat => c5One) =
        (fun u => c5Mul ((fun _ : Nat => c5One) (u % 5)) ((fun _ : Nat => c5One) (u / 5))) := by
      funext _
      simp [c5One_mul]
    conv => lhs; rw [hfun]
    rw [U2_cyc5_tensor n (fun _ => c5One) (fun _ => c5One), h1d, U2_cyc5_const_one n, scalar5_mul]
    congr 1
    have he : 5 ^ (3 * (n + 1)) = 125 * 5 ^ (3 * n) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, Nat.pow_add]
      omega
    rw [he]
    exact Int.natCast_mul 125 (5 ^ (3 * n))

/-- Exact maximal `U^3` benchmark for the constant-1 function: `U^3(1) = 5^{4n} · 1`. -/
theorem U3_cyc5_const_one : ∀ n, U3_cyc5 n (fun _ => c5One) = scalar5 ((5 ^ (4 * n) : Nat) : Int)
  | 0 => by
    unfold U3_cyc5 U2_cyc5 deriv5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, c5One, scalar5, c5Zero]
  | n + 1 => by
    have h1d : U3_cyc5 1 (fun _ => c5One) = scalar5 625 := by decide
    have hfun : (fun _ : Nat => c5One) =
        (fun u => c5Mul ((fun _ : Nat => c5One) (u % 5)) ((fun _ : Nat => c5One) (u / 5))) := by
      funext _
      simp [c5One_mul]
    conv => lhs; rw [hfun]
    rw [U3_cyc5_tensor n (fun _ => c5One) (fun _ => c5One), h1d, U3_cyc5_const_one n, scalar5_mul]
    congr 1
    have he : 5 ^ (4 * (n + 1)) = 625 * 5 ^ (4 * n) := by
      rw [show 4 * (n + 1) = 4 * n + 4 by omega, Nat.pow_add]
      omega
    rw [he]
    exact Int.natCast_mul 625 (5 ^ (4 * n))

/-- Exact maximal `T_4` benchmark for constant-1 functions: `T_4(1, 1, 1, 1) = 5^{2n} · 1`. -/
theorem T4_cyc5_const_one (n : Nat) :
    T4_cyc5 n (fun _ => c5One) (fun _ => c5One) (fun _ => c5One) (fun _ => c5One) =
    scalar5 ((5 ^ (2 * n) : Nat) : Int) := by
  unfold T4_cyc5
  have h1 : c5Mul (c5Mul c5One c5One) (c5Mul c5One c5One) = c5One := by decide
  rw [c5FinSum_congr (5 ^ n) (fun x _ => by
        rw [c5FinSum_congr (5 ^ n) (fun d _ => h1), c5FinSum_const, c5Mul_comm, c5One_mul])]
  rw [c5FinSum_const, scalar5_mul]
  congr 1
  have he : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [he]
  exact (Int.natCast_mul (5 ^ n) (5 ^ n)).symm

/-- Exact all-`n` `U^2` exponential decay for EVERY non-degenerate quadratic phase
    `quadPhase5k k n` (`k % 5 ≠ 0`), including all four factors `f, f^2, f^3, f^4` in `T_4`. -/
theorem m03_f5n_quadPhase5k_exact_u2_decay (k : Nat) (hk : k % 5 ≠ 0) :
    ∀ n, U2_cyc5 n (quadPhase5k k n) = scalar5 ((5 ^ (2 * n) : Nat) : Int)
  | 0 => by
    unfold U2_cyc5 deriv5 quadPhase5k quadSum5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, zeta5Pow, scalar5, c5Zero]
  | n + 1 => by
    have h1d_fin : ∀ r : Fin 5, r.val ≠ 0 →
        U2_cyc5 1 (fun x => zeta5Pow (r.val * (x * x))) = scalar5 25 := by decide
    have h1d : U2_cyc5 1 (fun x => zeta5Pow (k * (x * x))) = scalar5 25 := by
      have hfn : (fun x => zeta5Pow (k * (x * x))) = (fun x => zeta5Pow ((k % 5) * (x * x))) := by
        funext x
        exact zeta5Pow_mul_mod k (x * x)
      rw [hfn]
      exact h1d_fin ⟨k % 5, Nat.mod_lt k (by omega)⟩ hk
    have hfun : quadPhase5k k (n + 1) =
        (fun u => c5Mul ((fun x => zeta5Pow (k * (x * x))) (u % 5)) (quadPhase5k k n (u / 5))) := by
      funext u
      simp only [quadPhase5k, quadSum5, Nat.mul_add]
      rw [← zeta5Pow_add]
    rw [hfun, U2_cyc5_tensor n (fun x => zeta5Pow (k * (x * x))) (quadPhase5k k n), h1d,
        m03_f5n_quadPhase5k_exact_u2_decay k hk n, scalar5_mul]
    congr 1
    have he : 5 ^ (2 * (n + 1)) = 25 * 5 ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.pow_add]
      omega
    rw [he]
    exact Int.natCast_mul 25 (5 ^ (2 * n))

/-- Exact all-`n` `U^3` 100% maximality for EVERY `quadPhase5k k n` (`k : Nat`). -/
theorem m03_f5n_quadPhase5k_exact_u3_max (k : Nat) :
    ∀ n, U3_cyc5 n (quadPhase5k k n) = scalar5 ((5 ^ (4 * n) : Nat) : Int)
  | 0 => by
    unfold U3_cyc5 U2_cyc5 deriv5 quadPhase5k quadSum5
    simp [c5FinSum, c5Add, c5Mul, c5Conj, zeta5Pow, scalar5, c5Zero]
  | n + 1 => by
    have h1d_fin : ∀ r : Fin 5,
        U3_cyc5 1 (fun x => zeta5Pow (r.val * (x * x))) = scalar5 625 := by decide
    have h1d : U3_cyc5 1 (fun x => zeta5Pow (k * (x * x))) = scalar5 625 := by
      have hfn : (fun x => zeta5Pow (k * (x * x))) = (fun x => zeta5Pow ((k % 5) * (x * x))) := by
        funext x
        exact zeta5Pow_mul_mod k (x * x)
      rw [hfn]
      exact h1d_fin ⟨k % 5, Nat.mod_lt k (by omega)⟩
    have hfun : quadPhase5k k (n + 1) =
        (fun u => c5Mul ((fun x => zeta5Pow (k * (x * x))) (u % 5)) (quadPhase5k k n (u / 5))) := by
      funext u
      simp only [quadPhase5k, quadSum5, Nat.mul_add]
      rw [← zeta5Pow_add]
    rw [hfun, U3_cyc5_tensor n (fun x => zeta5Pow (k * (x * x))) (quadPhase5k k n), h1d,
        m03_f5n_quadPhase5k_exact_u3_max k n, scalar5_mul]
    congr 1
    have he : 5 ^ (4 * (n + 1)) = 625 * 5 ^ (4 * n) := by
      rw [show 4 * (n + 1) = 4 * n + 4 by omega, Nat.pow_add]
      omega
    rw [he]
    exact Int.natCast_mul 625 (5 ^ (4 * n))

/-- Simultaneous four-factor obstruction: for every `C : Nat`, there exists `n` such that
    ALL FOUR unit-modulus functions `f, f^2, f^3, f^4` in `T_4` simultaneously exhibit exact
    `U^2 = 5^{2n}` (exponentially below `U^2(1) = 5^{3n}` by a factor exceeding `C`), exact
    `U^3 = 5^{4n} = U^3(1)`, and exact `T_4(f, f^2, f^3, f^4) = 5^{2n} = T_4(1, 1, 1, 1)`. -/
theorem m03_disprove_universal_u2_controls_4ap_all_four (C : Nat) :
    ∃ n : Nat,
      (∀ k x, c5Mul (quadPhase5k k n x) (c5Conj (quadPhase5k k n x)) = c5One) ∧
      U2_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      U2_cyc5 n (quadPhase5k 2 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      U2_cyc5 n (quadPhase5k 3 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      U2_cyc5 n (quadPhase5k 4 n) = scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      U2_cyc5 n (fun _ => c5One) = scalar5 ((5 ^ (3 * n) : Nat) : Int) ∧
      U3_cyc5 n (quadPhase5 n) = scalar5 ((5 ^ (4 * n) : Nat) : Int) ∧
      T4_cyc5 n (quadPhase5 n) (quadPhase5k 2 n) (quadPhase5k 3 n) (quadPhase5k 4 n) =
        scalar5 ((5 ^ (2 * n) : Nat) : Int) ∧
      C * 5 ^ (2 * n) < 5 ^ (3 * n) := by
  obtain ⟨n, hu2, hu3, ht4, hlt⟩ := m03_disprove_universal_u2_controls_4ap C
  exact ⟨n,
    fun k x => quadPhase5k_unit_modulus k n x,
    hu2,
    m03_f5n_quadPhase5k_exact_u2_decay 2 (by decide) n,
    m03_f5n_quadPhase5k_exact_u2_decay 3 (by decide) n,
    m03_f5n_quadPhase5k_exact_u2_decay 4 (by decide) n,
    U2_cyc5_const_one n,
    hu3,
    ht4,
    hlt⟩

end Erdos142.M03F5nQuadU2Obstruction
