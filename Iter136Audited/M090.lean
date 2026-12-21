set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M090 — Exact `F_7^n` Cubic Phase `U^3` Decay, `U^4` Maximality & 5-AP Obstruction

- **Original atlas filename:** `M04_F7n_Cubic_U3_Obstruction.lean`
- **Namespace:** `Erdos142.M04F7nCubicU3Obstruction`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `E_FormalizedKnown`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module proves an
asymptotic bound on `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** The unedited draft extract contained zero mathematical
defects in any of its 28 theorem statements or internal proof claims, but failed
Lean 4.36.0 Core compilation purely due to Lean 4 syntax and tactic-engineering errors:
semicolon-separated fields on one line in `structure Cyc7` (cascading through the file),
single-line `by omega; ...` and `by simp [...]; omega` tactic chains (`c7Add_assoc`,
`c7FinSum_add`, `c7FinSum_base7_split`, `U3_cyc7_tensor`, `U4_cyc7_tensor`), over-eager
recursive `unfold f7Add` / `unfold cubicSum7` expansions (`f7Add_split_coord`,
`deriv7_tensor`, `m04_f7n_cubic_phase_exact_u3_decay`,
`m04_f7n_cubic_phase_exact_u4_max`), un-beta-reduced lambda applications in
`deriv7_tensor`, over-broad `Nat.pow_succ`/`Nat.mul_comm` rewriting into inner binders
in `U2_cyc7_tensor`, redundant `simp only [Nat.pow_one]` steps, and an unused `c7Zero`
simp argument. All 28 original theorems are proved verbatim without weakening in
standalone zero-import Lean 4.36.0 Core, using an algebraic 1D discrete-derivative
evaluation (avoiding heavy kernel `decide` reduction on `7^4` terms).

**Exact formal boundary:** This module unconditionally machine-checks, for every
dimension `n : Nat`, in exact 7th cyclotomic arithmetic `Z[ζ_7]`:
1. The ring, conjugation, scalar-embedding, root-of-unity addition, and base-7 finite-sum
   splitting laws of `Z[ζ_7]`, together with exact tensor multiplicativity of the
   unnormalized Gowers norms `U2_cyc7`, `U3_cyc7`, and `U4_cyc7` on `F_7^n`.
2. For the diagonal cubic phase `g(x) = ζ_7^{∑_{i<n} x_i^3}` (and, in Part 3, every
   nonzero power `g^k` with `k % 7 ≠ 0`):
   - exact exponential `U^3` decay `U3_cyc7 n g = 637^n · 1` against the constant-1
     baseline `U3_cyc7 n 1 = 2401^n · 1` (ratio `(13 / 49)^n`),
   - exact 100% `U^4` maximality `U4_cyc7 n g = 16807^n · 1 = U4_cyc7 n 1`, and
   - exact 100% 5-AP multilinear correlation `T5_cyc7 n g g^3 g^6 g^3 g = 49^n · 1 = T5_cyc7 n 1 1 1 1 1`,
     with every factor satisfying exact unit modulus `|g^k(x)|^2 = 1`.
3. The all-constant (and, in Part 3, all-constant/all-exponent) refutation showing that
   no universal `U^3`-norm bound can control 5-AP multilinear forms `T_5` across all
   dimensions `n` over `F_7^n`.

This formalizes the classical finite-field cubic-phase obstruction (Gowers 2001) showing
that Gowers `U^3` does not control 5-APs and `U^4` is necessary. It does not prove the
`U^4` inverse theorem, construct dense 5-AP-free subsets of `{1, ..., N}`, or establish
asymptotic bounds on `r_5(N)`.
-/

namespace Erdos142.M04F7nCubicU3Obstruction

/-! ### Part 1: Exact Cyclotomic Ring `Z[ζ_7]` & Finite Sums -/

structure Cyc7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
deriving DecidableEq

def c7Zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0⟩
def c7One : Cyc7 := ⟨1, 0, 0, 0, 0, 0⟩
def scalar7 (m : Int) : Cyc7 := ⟨m, 0, 0, 0, 0, 0⟩

def c7Add (a b : Cyc7) : Cyc7 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

def c7Mul (a b : Cyc7) : Cyc7 :=
  let r0 := a.c0 * b.c0 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let r1 := a.c0 * b.c1 + a.c1 * b.c0 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let r2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c4 * b.c5 + a.c5 * b.c4
  let r3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c5 * b.c5
  let r4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let r5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let r6 := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  ⟨r0 - r6, r1 - r6, r2 - r6, r3 - r6, r4 - r6, r5 - r6⟩

def c7Conj (a : Cyc7) : Cyc7 :=
  ⟨a.c0 - a.c1, -a.c1, a.c5 - a.c1, a.c4 - a.c1, a.c3 - a.c1, a.c2 - a.c1⟩

def zeta7Pow (e : Nat) : Cyc7 :=
  match e % 7 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1⟩

theorem c7Add_zero (a : Cyc7) : c7Add a c7Zero = a := by
  cases a
  simp [c7Add, c7Zero]

theorem c7Add_assoc (a b c : Cyc7) : c7Add (c7Add a b) c = c7Add a (c7Add b c) := by
  cases a
  cases b
  cases c
  simp only [c7Add, Cyc7.mk.injEq]
  omega

theorem c7Mul_zero (a : Cyc7) : c7Mul a c7Zero = c7Zero := by
  cases a
  simp [c7Mul, c7Zero]

theorem c7Zero_mul (a : Cyc7) : c7Mul c7Zero a = c7Zero := by
  cases a
  simp [c7Mul, c7Zero]

theorem c7One_mul (a : Cyc7) : c7Mul c7One a = a := by
  cases a
  simp [c7Mul, c7One]

theorem c7Mul_add_left (a b c : Cyc7) : c7Mul a (c7Add b c) = c7Add (c7Mul a b) (c7Mul a c) := by
  cases a
  cases b
  cases c
  simp only [c7Mul, c7Add, Cyc7.mk.injEq]
  grind

theorem c7Mul_add_right (a b c : Cyc7) : c7Mul (c7Add a b) c = c7Add (c7Mul a c) (c7Mul b c) := by
  cases a
  cases b
  cases c
  simp only [c7Mul, c7Add, Cyc7.mk.injEq]
  grind

theorem c7Mul_assoc (a b c : Cyc7) : c7Mul (c7Mul a b) c = c7Mul a (c7Mul b c) := by
  cases a
  cases b
  cases c
  simp only [c7Mul, Cyc7.mk.injEq]
  grind

theorem c7Mul_comm (a b : Cyc7) : c7Mul a b = c7Mul b a := by
  cases a
  cases b
  simp only [c7Mul, Cyc7.mk.injEq]
  grind

theorem c7Conj_mul (a b : Cyc7) : c7Conj (c7Mul a b) = c7Mul (c7Conj a) (c7Conj b) := by
  cases a
  cases b
  simp only [c7Conj, c7Mul, Cyc7.mk.injEq]
  grind

theorem scalar7_mul (m n : Int) : c7Mul (scalar7 m) (scalar7 n) = scalar7 (m * n) := by
  simp [scalar7, c7Mul]

theorem scalar7_add (m n : Int) : c7Add (scalar7 m) (scalar7 n) = scalar7 (m + n) := by
  simp [scalar7, c7Add]

theorem zeta7Pow_add (a b : Nat) : c7Mul (zeta7Pow a) (zeta7Pow b) = zeta7Pow (a + b) := by
  have h : ∀ x y : Fin 7, c7Mul (zeta7Pow x.val) (zeta7Pow y.val) = zeta7Pow ((x.val + y.val) % 7) := by
    decide
  have hr := h ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨b % 7, Nat.mod_lt b (by omega)⟩
  have he : (a % 7 + b % 7) % 7 = (a + b) % 7 := (Nat.add_mod a b 7).symm
  unfold zeta7Pow at hr ⊢
  simp only [Nat.mod_mod] at hr
  rw [he] at hr
  exact hr

def c7FinSum (f : Nat → Cyc7) : Nat → Cyc7
  | 0 => c7Zero
  | k + 1 => c7Add (c7FinSum f k) (f k)

theorem c7FinSum_congr {f g : Nat → Cyc7} :
    ∀ k, (∀ i, i < k → f i = g i) → c7FinSum f k = c7FinSum g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [c7FinSum]
    rw [c7FinSum_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem c7FinSum_add (f g : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => c7Add (f i) (g i)) k = c7Add (c7FinSum f k) (c7FinSum g k)
  | 0 => by simp [c7FinSum, c7Add, c7Zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_add f g k]
    cases c7FinSum f k
    cases c7FinSum g k
    cases f k
    cases g k
    simp only [c7Add, Cyc7.mk.injEq]
    omega

theorem c7FinSum_mul_left (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => c7Mul c (f i)) k = c7Mul c (c7FinSum f k)
  | 0 => by simp [c7FinSum, c7Mul_zero]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_left c f k, c7Mul_add_left]

theorem c7FinSum_mul_right (c : Cyc7) (f : Nat → Cyc7) :
    ∀ k, c7FinSum (fun i => c7Mul (f i) c) k = c7Mul (c7FinSum f k) c
  | 0 => by simp [c7FinSum, c7Zero_mul]
  | k + 1 => by
    simp only [c7FinSum]
    rw [c7FinSum_mul_right c f k, c7Mul_add_right]

theorem c7FinSum_const (c : Cyc7) :
    ∀ k, c7FinSum (fun _ => c) k = c7Mul (scalar7 (k : Int)) c
  | 0 => by
    have h0 : scalar7 (0 : Int) = c7Zero := rfl
    simp only [c7FinSum, Int.ofNat_zero, h0, c7Zero_mul]
  | k + 1 => by
    simp only [c7FinSum, c7FinSum_const c k]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, ← scalar7_add, c7Mul_add_right, show scalar7 1 = c7One from rfl, c7One_mul]

theorem c7FinSum_base7_split (f : Nat → Cyc7) :
    ∀ m, c7FinSum f (7 * m) = c7FinSum (fun r => c7FinSum (fun q => f (r + 7 * q)) m) 7
  | 0 => by simp [c7FinSum, c7Add, c7Zero]
  | m + 1 => by
    have hsplit : ∀ k, c7FinSum f (7 * m + k) =
        c7Add (c7FinSum f (7 * m)) (c7FinSum (fun r => f (r + 7 * m)) k) := by
      intro k
      induction k with
      | zero => simp [c7FinSum, c7Add_zero]
      | succ r ihr =>
        have he : 7 * m + (r + 1) = (7 * m + r) + 1 := by omega
        rw [he]
        simp only [c7FinSum]
        rw [ihr, Nat.add_comm r (7 * m), c7Add_assoc]
    rw [Nat.mul_succ, hsplit 7, c7FinSum_base7_split f m, ← c7FinSum_add]
    apply c7FinSum_congr 7
    intro r _
    simp [c7FinSum]

/-! ### Part 2: `F_7^n` Arithmetic, Tensor Product Cubic Phase `ζ_7^{∑ x_i^3}`, and Exact `U^3`, `U^4`, `T_5` -/

def f7Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 7 + y % 7) % 7 + 7 * f7Add n (x / 7) (y / 7)

def cubicSum7 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 7) * (x % 7) * (x % 7) + cubicSum7 n (x / 7)

def cubicPhase7 (n x : Nat) : Cyc7 := zeta7Pow (cubicSum7 n x)
def cubicPhase7k (k n x : Nat) : Cyc7 := zeta7Pow (k * cubicSum7 n x)

def deriv7 (n : Nat) (f : Nat → Cyc7) (h x : Nat) : Cyc7 :=
  c7Mul (f x) (c7Conj (f (f7Add n x h)))

def U2_cyc7 (n : Nat) (f : Nat → Cyc7) : Cyc7 :=
  c7FinSum (fun h =>
    let s := c7FinSum (fun x => deriv7 n f h x) (7 ^ n)
    c7Mul s (c7Conj s)) (7 ^ n)

def U3_cyc7 (n : Nat) (f : Nat → Cyc7) : Cyc7 :=
  c7FinSum (fun h1 => U2_cyc7 n (deriv7 n f h1)) (7 ^ n)

def U4_cyc7 (n : Nat) (f : Nat → Cyc7) : Cyc7 :=
  c7FinSum (fun h1 => U3_cyc7 n (deriv7 n f h1)) (7 ^ n)

def T5_cyc7 (n : Nat) (f0 f1 f2 f3 f4 : Nat → Cyc7) : Cyc7 :=
  c7FinSum (fun x => c7FinSum (fun d =>
    let x1 := f7Add n x d
    let x2 := f7Add n x1 d
    let x3 := f7Add n x2 d
    let x4 := f7Add n x3 d
    c7Mul (c7Mul (c7Mul (f0 x) (f1 x1)) (c7Mul (f2 x2) (f3 x3))) (f4 x4)) (7 ^ n)) (7 ^ n)

theorem f7Add_split_coord (n r1 r2 q1 q2 : Nat) (hr1 : r1 < 7) (hr2 : r2 < 7) :
    f7Add (n + 1) (r1 + 7 * q1) (r2 + 7 * q2) = (r1 + r2) % 7 + 7 * f7Add n q1 q2 := by
  simp only [f7Add]
  have m1 : (r1 + 7 * q1) % 7 = r1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
  have d1 : (r1 + 7 * q1) / 7 = q1 := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr1, Nat.zero_add]
  have m2 : (r2 + 7 * q2) % 7 = r2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr2]
  have d2 : (r2 + 7 * q2) / 7 = q2 := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr2, Nat.zero_add]
  rw [m1, d1, m2, d2]

theorem deriv7_tensor (n : Nat) (f1 fn : Nat → Cyc7) (r_h q_h r_x q_x : Nat)
    (hrh : r_h < 7) (hrx : r_x < 7) :
    deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (r_h + 7 * q_h) (r_x + 7 * q_x) =
    c7Mul (deriv7 1 f1 r_h r_x) (deriv7 n fn q_h q_x) := by
  simp only [deriv7]
  rw [f7Add_split_coord n r_x r_h q_x q_h hrx hrh]
  have m1 : (r_x + 7 * q_x) % 7 = r_x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrx]
  have d1 : (r_x + 7 * q_x) / 7 = q_x := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrx, Nat.zero_add]
  have m2 : ((r_x + r_h) % 7 + 7 * f7Add n q_x q_h) % 7 = (r_x + r_h) % 7 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have d2 : ((r_x + r_h) % 7 + 7 * f7Add n q_x q_h) / 7 = f7Add n q_x q_h := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
  have h1d : f7Add 1 r_x r_h = (r_x + r_h) % 7 := by
    simp [f7Add, Nat.mod_eq_of_lt hrx, Nat.mod_eq_of_lt hrh]
  rw [m1, d1, m2, d2, h1d, c7Conj_mul]
  rw [c7Mul_assoc, ← c7Mul_assoc (fn q_x), c7Mul_comm (fn q_x), c7Mul_assoc, ← c7Mul_assoc]

theorem U2_cyc7_tensor (n : Nat) (f1 fn : Nat → Cyc7) :
    U2_cyc7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) =
    c7Mul (U2_cyc7 1 f1) (U2_cyc7 n fn) := by
  unfold U2_cyc7
  have hpow : 7 ^ (n + 1) = 7 * 7 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  conv => lhs; arg 2; rw [hpow]
  rw [c7FinSum_base7_split]
  have h1 : ∀ rh, rh < 7 →
      c7FinSum (fun qh =>
        let s := c7FinSum (fun x => deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh) x) (7 ^ (n + 1))
        c7Mul s (c7Conj s)) (7 ^ n) =
      c7Mul (let s1 := c7FinSum (fun rx => deriv7 1 f1 rh rx) 7; c7Mul s1 (c7Conj s1))
            (c7FinSum (fun qh => let sn := c7FinSum (fun qx => deriv7 n fn qh qx) (7 ^ n); c7Mul sn (c7Conj sn)) (7 ^ n)) := by
    intro rh hrh
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro qh _
    have hs : c7FinSum (fun x => deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh) x) (7 ^ (n + 1)) =
              c7Mul (c7FinSum (fun rx => deriv7 1 f1 rh rx) 7) (c7FinSum (fun qx => deriv7 n fn qh qx) (7 ^ n)) := by
      rw [hpow, c7FinSum_base7_split]
      have hx : ∀ rx, rx < 7 →
          c7FinSum (fun qx => deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh) (rx + 7 * qx)) (7 ^ n) =
          c7Mul (deriv7 1 f1 rh rx) (c7FinSum (fun qx => deriv7 n fn qh qx) (7 ^ n)) := by
        intro rx hrx
        rw [← c7FinSum_mul_left]
        apply c7FinSum_congr (7 ^ n)
        intro qx _
        exact deriv7_tensor n f1 fn rh qh rx qx hrh hrx
      rw [c7FinSum_congr 7 hx, c7FinSum_mul_right]
    simp only [hs, c7Conj_mul]
    rw [c7Mul_assoc, ← c7Mul_assoc (c7FinSum _ (7 ^ n)), c7Mul_comm (c7FinSum _ (7 ^ n)), c7Mul_assoc, ← c7Mul_assoc]
  rw [c7FinSum_congr 7 h1, c7FinSum_mul_right]

theorem U3_cyc7_tensor (n : Nat) (f1 fn : Nat → Cyc7) :
    U3_cyc7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) =
    c7Mul (U3_cyc7 1 f1) (U3_cyc7 n fn) := by
  unfold U3_cyc7
  have hpow : 7 ^ (n + 1) = 7 * 7 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, c7FinSum_base7_split]
  have h1 : ∀ rh, rh < 7 →
      c7FinSum (fun qh => U2_cyc7 (n + 1) (deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh))) (7 ^ n) =
      c7Mul (U2_cyc7 1 (deriv7 1 f1 rh)) (c7FinSum (fun qh => U2_cyc7 n (deriv7 n fn qh)) (7 ^ n)) := by
    intro rh hrh
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro qh _
    have hfun : deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh) =
                (fun u => c7Mul (deriv7 1 f1 rh (u % 7)) (deriv7 n fn qh (u / 7))) := by
      funext u
      have hu : u = u % 7 + 7 * (u / 7) := by omega
      conv => lhs; rw [hu]
      exact deriv7_tensor n f1 fn rh qh (u % 7) (u / 7) hrh (Nat.mod_lt u (by omega))
    rw [hfun, U2_cyc7_tensor]
  rw [c7FinSum_congr 7 h1, c7FinSum_mul_right]

theorem U4_cyc7_tensor (n : Nat) (f1 fn : Nat → Cyc7) :
    U4_cyc7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) =
    c7Mul (U4_cyc7 1 f1) (U4_cyc7 n fn) := by
  unfold U4_cyc7
  have hpow : 7 ^ (n + 1) = 7 * 7 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, c7FinSum_base7_split]
  have h1 : ∀ rh, rh < 7 →
      c7FinSum (fun qh => U3_cyc7 (n + 1) (deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh))) (7 ^ n) =
      c7Mul (U3_cyc7 1 (deriv7 1 f1 rh)) (c7FinSum (fun qh => U3_cyc7 n (deriv7 n fn qh)) (7 ^ n)) := by
    intro rh hrh
    rw [← c7FinSum_mul_left]
    apply c7FinSum_congr (7 ^ n)
    intro qh _
    have hfun : deriv7 (n + 1) (fun u => c7Mul (f1 (u % 7)) (fn (u / 7))) (rh + 7 * qh) =
                (fun u => c7Mul (deriv7 1 f1 rh (u % 7)) (deriv7 n fn qh (u / 7))) := by
      funext u
      have hu : u = u % 7 + 7 * (u / 7) := by omega
      conv => lhs; rw [hu]
      exact deriv7_tensor n f1 fn rh qh (u % 7) (u / 7) hrh (Nat.mod_lt u (by omega))
    rw [hfun, U3_cyc7_tensor]
  rw [c7FinSum_congr 7 h1, c7FinSum_mul_right]

/-! #### Fast Algebraic 1D Helpers for Exact `U^3` and `U^4` Evaluation on `F_7` -/

private theorem zeta7Pow_mod (e : Nat) : zeta7Pow (e % 7) = zeta7Pow e := by
  unfold zeta7Pow
  simp only [Nat.mod_mod]

private theorem zeta7Pow_eq_of_mod_eq {a b : Nat} (h : a % 7 = b % 7) :
    zeta7Pow a = zeta7Pow b := by
  unfold zeta7Pow
  rw [h]

private theorem c7Conj_zeta7Pow (e : Nat) : c7Conj (zeta7Pow e) = zeta7Pow (6 * e) := by
  have h : ∀ x : Fin 7, c7Conj (zeta7Pow x.val) = zeta7Pow ((6 * x.val) % 7) := by decide
  have hr := h ⟨e % 7, Nat.mod_lt e (by omega)⟩
  rw [zeta7Pow_mod] at hr
  rw [hr]
  apply zeta7Pow_eq_of_mod_eq
  rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem deriv7_zeta7Pow (n : Nat) (P : Nat → Nat) (h x : Nat) :
    deriv7 n (fun u => zeta7Pow (P u)) h x = zeta7Pow (P x + 6 * P (f7Add n x h)) := by
  unfold deriv7
  rw [c7Conj_zeta7Pow, zeta7Pow_add]

private theorem zeta7Pow_unit_modulus_aux (e : Nat) :
    c7Mul (zeta7Pow e) (c7Conj (zeta7Pow e)) = c7One := by
  rw [c7Conj_zeta7Pow, zeta7Pow_add]
  have h7 : (e + 6 * e) % 7 = 0 := by omega
  unfold zeta7Pow
  rw [h7]
  rfl

private theorem c7FinSum_zeta7Pow_linear (c : Nat) :
    c7FinSum (fun x => zeta7Pow (c * x)) 7 =
    if c % 7 = 0 then scalar7 7 else c7Zero := by
  have hf : ∀ r : Fin 7,
      c7FinSum (fun x => zeta7Pow (r.val * x)) 7 =
      if r.val = 0 then scalar7 7 else c7Zero := by decide
  have hr := hf ⟨c % 7, Nat.mod_lt c (by omega)⟩
  have hcongr : c7FinSum (fun x => zeta7Pow (c * x)) 7 =
      c7FinSum (fun x => zeta7Pow ((c % 7) * x)) 7 := by
    apply c7FinSum_congr 7
    intro x _
    apply zeta7Pow_eq_of_mod_eq
    rw [Nat.mul_mod c x, Nat.mul_mod (c % 7) x, Nat.mod_mod c 7]
  rw [hcongr, hr]

private theorem mod7_add_congr {u1 u2 v1 v2 : Nat}
    (h1 : u1 % 7 = v1 % 7) (h2 : u2 % 7 = v2 % 7) :
    (u1 + u2) % 7 = (v1 + v2) % 7 := by
  rw [Nat.add_mod u1 u2, h1, h2, ← Nat.add_mod v1 v2]

private theorem mod7_mul_congr {u1 u2 v1 v2 : Nat}
    (h1 : u1 % 7 = v1 % 7) (h2 : u2 % 7 = v2 % 7) :
    (u1 * u2) % 7 = (v1 * v2) % 7 := by
  rw [Nat.mul_mod u1 u2, h1, h2, ← Nat.mul_mod v1 v2]

private theorem deriv7_1_cubic_step1 (k h1 : Nat) :
    deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1 =
    fun x => zeta7Pow (k * (x * x * x) + 6 * (k * (((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7)))) := by
  funext x
  rw [deriv7_zeta7Pow]
  have hf1 : f7Add 1 x h1 = (x % 7 + h1 % 7) % 7 := by
    simp [f7Add]
  rw [hf1]

private theorem cubic_d2_mod7 (k h1 h2 x : Nat) :
    (k * (x * x * x) +
      6 * (k * (((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7))) +
      6 * (k * (((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7)) +
        6 * (k * (((((x % 7 + h2 % 7) % 7) % 7 + h1 % 7) % 7) *
                  ((((x % 7 + h2 % 7) % 7) % 7 + h1 % 7) % 7) *
                  ((((x % 7 + h2 % 7) % 7) % 7 + h1 % 7) % 7))))) % 7 =
    (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x) % 7 := by
  have h1d : ∀ a b c d : Fin 7,
      (a.val * (d.val * d.val * d.val) +
        6 * (a.val * (((d.val + b.val) % 7) * ((d.val + b.val) % 7) * ((d.val + b.val) % 7))) +
        6 * (a.val * (((d.val + c.val) % 7) * ((d.val + c.val) % 7) * ((d.val + c.val) % 7)) +
          6 * (a.val * (((((d.val + c.val) % 7) + b.val) % 7) *
                        ((((d.val + c.val) % 7) + b.val) % 7) *
                        ((((d.val + c.val) % 7) + b.val) % 7))))) % 7 =
      (3 * a.val * b.val * c.val * (b.val + c.val) + 6 * a.val * b.val * c.val * d.val) % 7 := by
    decide
  have hr := h1d ⟨k % 7, Nat.mod_lt k (by omega)⟩ ⟨h1 % 7, Nat.mod_lt h1 (by omega)⟩
    ⟨h2 % 7, Nat.mod_lt h2 (by omega)⟩ ⟨x % 7, Nat.mod_lt x (by omega)⟩
  simp only [Nat.mod_mod]
  have hL : (k * (x * x * x) +
      6 * (k * (((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7))) +
      6 * (k * (((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7)) +
        6 * (k * (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7 *
                  (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7) *
                  (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7))))) % 7 =
      ((k % 7) * ((x % 7) * (x % 7) * (x % 7)) +
      6 * ((k % 7) * (((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7) * ((x % 7 + h1 % 7) % 7))) +
      6 * ((k % 7) * (((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7) * ((x % 7 + h2 % 7) % 7)) +
        6 * ((k % 7) * (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7 *
                  (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7) *
                  (((x % 7 + h2 % 7) % 7 + h1 % 7) % 7))))) % 7 := by
    have hk : k % 7 = (k % 7) % 7 := (Nat.mod_mod k 7).symm
    have hx : x % 7 = (x % 7) % 7 := (Nat.mod_mod x 7).symm
    have hkx : (k * (x * x * x)) % 7 = ((k % 7) * ((x % 7) * (x % 7) * (x % 7))) % 7 :=
      mod7_mul_congr hk (mod7_mul_congr (mod7_mul_congr hx hx) hx)
    exact mod7_add_congr
      (mod7_add_congr hkx (mod7_mul_congr rfl (mod7_mul_congr hk rfl)))
      (mod7_mul_congr rfl (mod7_add_congr (mod7_mul_congr hk rfl) (mod7_mul_congr rfl (mod7_mul_congr hk rfl))))
  have hR : (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x) % 7 =
      (3 * (k % 7) * (h1 % 7) * (h2 % 7) * (h1 % 7 + h2 % 7) +
       6 * (k % 7) * (h1 % 7) * (h2 % 7) * (x % 7)) % 7 := by
    have hk : k % 7 = (k % 7) % 7 := (Nat.mod_mod k 7).symm
    have hh1 : h1 % 7 = (h1 % 7) % 7 := (Nat.mod_mod h1 7).symm
    have hh2 : h2 % 7 = (h2 % 7) % 7 := (Nat.mod_mod h2 7).symm
    have hx : x % 7 = (x % 7) % 7 := (Nat.mod_mod x 7).symm
    exact mod7_add_congr
      (mod7_mul_congr (mod7_mul_congr (mod7_mul_congr (mod7_mul_congr rfl hk) hh1) hh2) (mod7_add_congr hh1 hh2))
      (mod7_mul_congr (mod7_mul_congr (mod7_mul_congr (mod7_mul_congr rfl hk) hh1) hh2) hx)
  rw [hL, hR]
  exact hr

private theorem deriv7_1_cubic_step2 (k h1 h2 : Nat) :
    deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2 =
    fun x => zeta7Pow (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x) := by
  funext x
  rw [deriv7_1_cubic_step1, deriv7_zeta7Pow]
  have hf1 : f7Add 1 x h2 = (x % 7 + h2 % 7) % 7 := by simp [f7Add]
  rw [hf1]
  exact zeta7Pow_eq_of_mod_eq (cubic_d2_mod7 k h1 h2 x)

private theorem deriv7_1_cubic_step3 (k h1 h2 h3 : Nat) :
    deriv7 1 (deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2) h3 =
    fun _ => zeta7Pow (k * h1 * h2 * h3) := by
  funext x
  rw [deriv7_1_cubic_step2, deriv7_zeta7Pow]
  have hf1 : f7Add 1 x h3 = (x % 7 + h3 % 7) % 7 := by simp [f7Add]
  rw [hf1]
  apply zeta7Pow_eq_of_mod_eq
  have hstep :
      (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x +
       6 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * ((x % 7 + h3 % 7) % 7))) % 7 =
      (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x +
       6 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * (x + h3))) % 7 := by
    have hx3 : ((x % 7 + h3 % 7) % 7) % 7 = (x + h3) % 7 := by
      rw [Nat.mod_mod, ← Nat.add_mod]
    have hm : (6 * k * h1 * h2 * ((x % 7 + h3 % 7) % 7)) % 7 = (6 * k * h1 * h2 * (x + h3)) % 7 := by
      rw [Nat.mul_mod (6 * k * h1 * h2), hx3, ← Nat.mul_mod]
    have ha : (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * ((x % 7 + h3 % 7) % 7)) % 7 =
              (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * (x + h3)) % 7 := by
      rw [Nat.add_mod, hm, ← Nat.add_mod]
    have h6a : (6 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * ((x % 7 + h3 % 7) % 7))) % 7 =
               (6 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * (x + h3))) % 7 := by
      rw [Nat.mul_mod 6, ha, ← Nat.mul_mod 6]
    rw [Nat.add_mod, h6a, ← Nat.add_mod]
  rw [hstep]
  have hid :
      3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x +
      6 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * (x + h3)) =
      k * h1 * h2 * h3 + 7 * (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x + 5 * k * h1 * h2 * h3) := by
    grind
  rw [hid, Nat.add_mul_mod_self_left]

private theorem U3_cyc7_1_cubic_k (k : Nat) (hk : k % 7 ≠ 0) :
    U3_cyc7 1 (fun x => zeta7Pow (k * (x * x * x))) = scalar7 637 := by
  unfold U3_cyc7 U2_cyc7
  simp only [Nat.pow_one]
  have hinner : ∀ h1 h2,
      (let s := c7FinSum (fun x => deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2 x) 7
       c7Mul s (c7Conj s)) =
      if (h1 * h2) % 7 = 0 then scalar7 49 else c7Zero := by
    intro h1 h2
    have hs : c7FinSum (fun x => deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2 x) 7 =
        c7Mul (zeta7Pow (3 * k * h1 * h2 * (h1 + h2)))
              (if (6 * k * h1 * h2) % 7 = 0 then scalar7 7 else c7Zero) := by
      rw [deriv7_1_cubic_step2]
      have hsep : c7FinSum (fun x => zeta7Pow (3 * k * h1 * h2 * (h1 + h2) + 6 * k * h1 * h2 * x)) 7 =
          c7FinSum (fun x => c7Mul (zeta7Pow (3 * k * h1 * h2 * (h1 + h2))) (zeta7Pow (6 * k * h1 * h2 * x))) 7 := by
        apply c7FinSum_congr 7
        intro x _
        rw [zeta7Pow_add]
      rw [hsep, c7FinSum_mul_left, c7FinSum_zeta7Pow_linear]
    have hiff : (6 * k * h1 * h2) % 7 = 0 ↔ (h1 * h2) % 7 = 0 := by
      have h7 : ∀ a b : Fin 7, a.val ≠ 0 → ((6 * a.val * b.val) % 7 = 0 ↔ b.val = 0) := by decide
      have hr := h7 ⟨k % 7, Nat.mod_lt k (by omega)⟩ ⟨(h1 * h2) % 7, Nat.mod_lt (h1 * h2) (by omega)⟩ hk
      have heq : (6 * k * h1 * h2) % 7 = (6 * (k % 7) * ((h1 * h2) % 7)) % 7 := by
        have hassoc : 6 * k * h1 * h2 = 6 * k * (h1 * h2) := by grind
        rw [hassoc, Nat.mul_mod (6 * k), Nat.mul_mod 6 k,
            Nat.mul_mod (6 * (k % 7)), Nat.mul_mod 6 (k % 7)]
        simp only [Nat.mod_mod]
      rw [heq]
      exact hr
    dsimp only
    rw [hs]
    by_cases hz : (h1 * h2) % 7 = 0
    · have hz' : (6 * k * h1 * h2) % 7 = 0 := hiff.mpr hz
      simp only [hz, hz', ↓reduceIte]
      rw [c7Conj_mul, c7Mul_assoc, ← c7Mul_assoc (scalar7 7), c7Mul_comm (scalar7 7),
          c7Mul_assoc, ← c7Mul_assoc, zeta7Pow_unit_modulus_aux, c7One_mul]
      decide
    · have hz' : (6 * k * h1 * h2) % 7 ≠ 0 := fun hc => hz (hiff.mp hc)
      simp only [hz, hz', ↓reduceIte, c7Mul_zero, c7Zero_mul]
  have hsum :
      c7FinSum (fun h1 => c7FinSum (fun h2 =>
        let s := c7FinSum (fun x => deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2 x) 7
        c7Mul s (c7Conj s)) 7) 7 =
      c7FinSum (fun h1 => c7FinSum (fun h2 =>
        if (h1 * h2) % 7 = 0 then scalar7 49 else c7Zero) 7) 7 := by
    apply c7FinSum_congr 7
    intro h1 _
    apply c7FinSum_congr 7
    intro h2 _
    exact hinner h1 h2
  rw [hsum]
  decide

private theorem U4_cyc7_1_cubic_k (k : Nat) :
    U4_cyc7 1 (fun x => zeta7Pow (k * (x * x * x))) = scalar7 16807 := by
  unfold U4_cyc7 U3_cyc7 U2_cyc7
  simp only [Nat.pow_one]
  have hinner : ∀ h1 h2 h3,
      (let s := c7FinSum (fun x => deriv7 1 (deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2) h3 x) 7
       c7Mul s (c7Conj s)) = scalar7 49 := by
    intro h1 h2 h3
    dsimp only
    rw [deriv7_1_cubic_step3, c7FinSum_const, c7Conj_mul,
        c7Mul_assoc, ← c7Mul_assoc (zeta7Pow _), c7Mul_comm (zeta7Pow _),
        c7Mul_assoc, ← c7Mul_assoc,
        show c7Conj (scalar7 ((7 : Nat) : Int)) = scalar7 7 from rfl, scalar7_mul,
        zeta7Pow_unit_modulus_aux, c7Mul_comm, c7One_mul]
    rfl
  have h1 :
      c7FinSum (fun h1 => c7FinSum (fun h2 => c7FinSum (fun h3 =>
        let s := c7FinSum (fun x => deriv7 1 (deriv7 1 (deriv7 1 (fun u => zeta7Pow (k * (u * u * u))) h1) h2) h3 x) 7
        c7Mul s (c7Conj s)) 7) 7) 7 =
      c7FinSum (fun _ => c7FinSum (fun _ => c7FinSum (fun _ => scalar7 49) 7) 7) 7 := by
    apply c7FinSum_congr 7
    intro h1 _
    apply c7FinSum_congr 7
    intro h2 _
    apply c7FinSum_congr 7
    intro h3 _
    exact hinner h1 h2 h3
  rw [h1]
  decide

/-- **MAIN M04 THEOREM 1 (EXACT ALL-`n` `U^3` EXPONENTIAL DECAY ON `F_7^n`: `U^3(ζ_7^{∑ x_i^3}) = 637^n · 1`)**:
    Decays exponentially as `(13 / 49)^n` relative to `7^{4n} = 2401^n`. -/
theorem m04_f7n_cubic_phase_exact_u3_decay :
    ∀ n, U3_cyc7 n (cubicPhase7 n) = scalar7 ((637 ^ n : Nat) : Int)
  | 0 => by decide
  | n + 1 => by
    have h1d : U3_cyc7 1 (fun x => zeta7Pow (x * x * x)) = scalar7 637 := by
      have h := U3_cyc7_1_cubic_k 1 (by omega)
      have heq : (fun x => zeta7Pow (1 * (x * x * x))) = (fun x => zeta7Pow (x * x * x)) := by
        funext x
        simp
      rw [heq] at h
      exact h
    have hfun : cubicPhase7 (n + 1) =
        (fun u => c7Mul (zeta7Pow ((u % 7) * (u % 7) * (u % 7))) (cubicPhase7 n (u / 7))) := by
      funext u
      simp only [cubicPhase7, cubicSum7]
      rw [← zeta7Pow_add]
    rw [hfun, U3_cyc7_tensor n (fun x => zeta7Pow (x * x * x)) (cubicPhase7 n),
        h1d, m04_f7n_cubic_phase_exact_u3_decay n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- **MAIN M04 THEOREM 2 (EXACT ALL-`n` `U^4` 100% MAXIMALITY ON `F_7^n`: `U^4(ζ_7^{∑ x_i^3}) = 16807^n · 1`)**. -/
theorem m04_f7n_cubic_phase_exact_u4_max :
    ∀ n, U4_cyc7 n (cubicPhase7 n) = scalar7 ((16807 ^ n : Nat) : Int)
  | 0 => by decide
  | n + 1 => by
    have h1d : U4_cyc7 1 (fun x => zeta7Pow (x * x * x)) = scalar7 16807 := by
      have h := U4_cyc7_1_cubic_k 1
      have heq : (fun x => zeta7Pow (1 * (x * x * x))) = (fun x => zeta7Pow (x * x * x)) := by
        funext x
        simp
      rw [heq] at h
      exact h
    have hfun : cubicPhase7 (n + 1) =
        (fun u => c7Mul (zeta7Pow ((u % 7) * (u % 7) * (u % 7))) (cubicPhase7 n (u / 7))) := by
      funext u
      simp only [cubicPhase7, cubicSum7]
      rw [← zeta7Pow_add]
    rw [hfun, U4_cyc7_tensor n (fun x => zeta7Pow (x * x * x)) (cubicPhase7 n),
        h1d, m04_f7n_cubic_phase_exact_u4_max n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- **MAIN M04 THEOREM 3 (EXACT ALL-`n` 5-AP `T_5` 100% MAXIMALITY: `T_5(g, g^3, g^6, g^3, g) = 49^n · 1`)**. -/
theorem m04_f7n_cubic_phase_exact_t5_max :
    ∀ n, T5_cyc7 n (cubicPhase7 n) (cubicPhase7k 3 n) (cubicPhase7k 6 n) (cubicPhase7k 3 n) (cubicPhase7 n) =
         scalar7 ((49 ^ n : Nat) : Int) := by
  intro n
  unfold T5_cyc7
  have h1d_zero : ∀ a b : Nat,
      (a * a * a + 3 * (((a + b) % 7) * ((a + b) % 7) * ((a + b) % 7)) +
       6 * (((a + b + b) % 7) * ((a + b + b) % 7) * ((a + b + b) % 7)) +
       3 * (((a + b + b + b) % 7) * ((a + b + b + b) % 7) * ((a + b + b + b) % 7)) +
       (((a + b + b + b + b) % 7) * ((a + b + b + b + b) % 7) * ((a + b + b + b + b) % 7))) % 7 = 0 := by
    intro a b
    have hf : ∀ x y : Fin 7,
        (x.val * x.val * x.val + 3 * (((x.val + y.val) % 7) * ((x.val + y.val) % 7) * ((x.val + y.val) % 7)) +
         6 * (((x.val + y.val + y.val) % 7) * ((x.val + y.val + y.val) % 7) * ((x.val + y.val + y.val) % 7)) +
         3 * (((x.val + y.val + y.val + y.val) % 7) * ((x.val + y.val + y.val + y.val) % 7) * ((x.val + y.val + y.val + y.val) % 7)) +
         (((x.val + y.val + y.val + y.val + y.val) % 7) * ((x.val + y.val + y.val + y.val + y.val) % 7) * ((x.val + y.val + y.val + y.val + y.val) % 7))) % 7 = 0 := by
      decide
    have hr := hf ⟨a % 7, Nat.mod_lt a (by omega)⟩ ⟨b % 7, Nat.mod_lt b (by omega)⟩
    have e1 : (a + b) % 7 = (a % 7 + b % 7) % 7 :=
      mod7_add_congr (Nat.mod_mod a 7).symm (Nat.mod_mod b 7).symm
    have e2 : (a + b + b) % 7 = (a % 7 + b % 7 + b % 7) % 7 :=
      mod7_add_congr e1 (Nat.mod_mod b 7).symm
    have e3 : (a + b + b + b) % 7 = (a % 7 + b % 7 + b % 7 + b % 7) % 7 :=
      mod7_add_congr e2 (Nat.mod_mod b 7).symm
    have e4 : (a + b + b + b + b) % 7 = (a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7 :=
      mod7_add_congr e3 (Nat.mod_mod b 7).symm
    have ha3 : (a * a * a) % 7 = ((a % 7) * (a % 7) * (a % 7)) % 7 :=
      mod7_mul_congr (mod7_mul_congr (Nat.mod_mod a 7).symm (Nat.mod_mod a 7).symm) (Nat.mod_mod a 7).symm
    rw [e1, e2, e3, e4]
    have hL :
        (a * a * a + 3 * (((a % 7 + b % 7) % 7) * ((a % 7 + b % 7) % 7) * ((a % 7 + b % 7) % 7)) +
         6 * (((a % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7) % 7)) +
         3 * (((a % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7) % 7)) +
         (((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7))) % 7 =
        ((a % 7) * (a % 7) * (a % 7) + 3 * (((a % 7 + b % 7) % 7) * ((a % 7 + b % 7) % 7) * ((a % 7 + b % 7) % 7)) +
         6 * (((a % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7) % 7)) +
         3 * (((a % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7) % 7)) +
         (((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7) * ((a % 7 + b % 7 + b % 7 + b % 7 + b % 7) % 7))) % 7 :=
      mod7_add_congr (mod7_add_congr (mod7_add_congr (mod7_add_congr ha3 rfl) rfl) rfl) rfl
    rw [hL]
    exact hr
  have hnd_zero : ∀ m x d,
      (cubicSum7 m x + 3 * cubicSum7 m (f7Add m x d) + 6 * cubicSum7 m (f7Add m (f7Add m x d) d) +
       3 * cubicSum7 m (f7Add m (f7Add m (f7Add m x d) d) d) +
       cubicSum7 m (f7Add m (f7Add m (f7Add m (f7Add m x d) d) d) d)) % 7 = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simp [cubicSum7]
    | succ q ih =>
      intro x d
      simp only [f7Add, cubicSum7]
      have hm1 : ((x % 7 + d % 7) % 7 + 7 * f7Add q (x / 7) (d / 7)) % 7 = (x + d) % 7 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod, ← Nat.add_mod]
      have hd1 : ((x % 7 + d % 7) % 7 + 7 * f7Add q (x / 7) (d / 7)) / 7 = f7Add q (x / 7) (d / 7) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hm1, hd1]
      have hm2 : (((x + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) % 7 = (x + d + d) % 7 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        exact mod7_add_congr (Nat.mod_mod (x + d) 7) (Nat.mod_mod d 7)
      have hd2 : (((x + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) / 7 = f7Add q (f7Add q (x / 7) (d / 7)) (d / 7) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hm2, hd2]
      have hm3 : (((x + d + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) % 7 = (x + d + d + d) % 7 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        exact mod7_add_congr (Nat.mod_mod (x + d + d) 7) (Nat.mod_mod d 7)
      have hd3 : (((x + d + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) / 7 = f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hm3, hd3]
      have hm4 : (((x + d + d + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) (d / 7)) % 7 = (x + d + d + d + d) % 7 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        exact mod7_add_congr (Nat.mod_mod (x + d + d + d) 7) (Nat.mod_mod d 7)
      have hd4 : (((x + d + d + d) % 7 + d % 7) % 7 + 7 * f7Add q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) (d / 7)) / 7 = f7Add q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) (d / 7) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hm4, hd4]
      have h0 := h1d_zero x d
      have htail := ih (x / 7) (d / 7)
      have hsplit : (x % 7 * (x % 7) * (x % 7) + cubicSum7 q (x / 7) +
          3 * ((x + d) % 7 * ((x + d) % 7) * ((x + d) % 7) + cubicSum7 q (f7Add q (x / 7) (d / 7))) +
          6 * ((x + d + d) % 7 * ((x + d + d) % 7) * ((x + d + d) % 7) + cubicSum7 q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7))) +
          3 * ((x + d + d + d) % 7 * ((x + d + d + d) % 7) * ((x + d + d + d) % 7) + cubicSum7 q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7))) +
          ((x + d + d + d + d) % 7 * ((x + d + d + d + d) % 7) * ((x + d + d + d + d) % 7) + cubicSum7 q (f7Add q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) (d / 7)))) =
          (x % 7 * (x % 7) * (x % 7) + 3 * ((x + d) % 7 * ((x + d) % 7) * ((x + d) % 7)) +
           6 * ((x + d + d) % 7 * ((x + d + d) % 7) * ((x + d + d) % 7)) +
           3 * ((x + d + d + d) % 7 * ((x + d + d + d) % 7) * ((x + d + d + d) % 7)) +
           ((x + d + d + d + d) % 7 * ((x + d + d + d + d) % 7) * ((x + d + d + d + d) % 7))) +
          (cubicSum7 q (x / 7) + 3 * cubicSum7 q (f7Add q (x / 7) (d / 7)) +
           6 * cubicSum7 q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) +
           3 * cubicSum7 q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) +
           cubicSum7 q (f7Add q (f7Add q (f7Add q (f7Add q (x / 7) (d / 7)) (d / 7)) (d / 7)) (d / 7))) := by
        grind
      rw [hsplit, Nat.add_mod, htail, Nat.add_zero, Nat.mod_mod]
      have hx3 : (x % 7 * (x % 7) * (x % 7)) % 7 = (x * x * x) % 7 :=
        mod7_mul_congr (mod7_mul_congr (Nat.mod_mod x 7) (Nat.mod_mod x 7)) (Nat.mod_mod x 7)
      have hhead :
          (x % 7 * (x % 7) * (x % 7) + 3 * ((x + d) % 7 * ((x + d) % 7) * ((x + d) % 7)) +
           6 * ((x + d + d) % 7 * ((x + d + d) % 7) * ((x + d + d) % 7)) +
           3 * ((x + d + d + d) % 7 * ((x + d + d + d) % 7) * ((x + d + d + d) % 7)) +
           ((x + d + d + d + d) % 7 * ((x + d + d + d + d) % 7) * ((x + d + d + d + d) % 7))) % 7 =
          (x * x * x + 3 * ((x + d) % 7 * ((x + d) % 7) * ((x + d) % 7)) +
           6 * ((x + d + d) % 7 * ((x + d + d) % 7) * ((x + d + d) % 7)) +
           3 * ((x + d + d + d) % 7 * ((x + d + d + d) % 7) * ((x + d + d + d) % 7)) +
           ((x + d + d + d + d) % 7 * ((x + d + d + d + d) % 7) * ((x + d + d + d + d) % 7))) % 7 :=
        mod7_add_congr (mod7_add_congr (mod7_add_congr (mod7_add_congr hx3 rfl) rfl) rfl) rfl
      rw [hhead]
      exact h0
  have hterm : ∀ x d, c7Mul (c7Mul (c7Mul (cubicPhase7 n x) (cubicPhase7k 3 n (f7Add n x d)))
      (c7Mul (cubicPhase7k 6 n (f7Add n (f7Add n x d) d)) (cubicPhase7k 3 n (f7Add n (f7Add n (f7Add n x d) d) d))))
      (cubicPhase7 n (f7Add n (f7Add n (f7Add n (f7Add n x d) d) d) d)) = c7One := by
    intro x d
    unfold cubicPhase7 cubicPhase7k
    rw [zeta7Pow_add, zeta7Pow_add, zeta7Pow_add, zeta7Pow_add]
    unfold zeta7Pow
    rw [← Nat.add_assoc, hnd_zero n x d]
    rfl
  have hrow : ∀ x, x < 7 ^ n →
      c7FinSum (fun d =>
        let x1 := f7Add n x d
        let x2 := f7Add n x1 d
        let x3 := f7Add n x2 d
        let x4 := f7Add n x3 d
        c7Mul (c7Mul (c7Mul (cubicPhase7 n x) (cubicPhase7k 3 n x1))
                     (c7Mul (cubicPhase7k 6 n x2) (cubicPhase7k 3 n x3)))
              (cubicPhase7 n x4)) (7 ^ n) =
      scalar7 ((7 ^ n : Nat) : Int) := by
    intro x _
    rw [c7FinSum_congr (7 ^ n) (fun d _ => hterm x d), c7FinSum_const, c7Mul_comm, c7One_mul]
  rw [c7FinSum_congr (7 ^ n) hrow, c7FinSum_const, scalar7_mul]
  congr 1
  have he : 49 ^ n = 7 ^ n * 7 ^ n := by rw [← Nat.mul_pow]
  rw [he, Int.natCast_mul]

/-- **MAIN M04 THEOREM 4 (ALL-CONSTANT DISPROOF OF QUADRATIC / `U^3` CONTROL FOR 5-APs)**:
    For EVERY constant `C : Nat`, there EXISTS a dimension `n` where `cubicPhase7 n` achieves
    100% maximal 5-AP correlation `T_5 = 49^n` and 100% maximal `U^4 = 16807^n`, yet `C * 637^n < 2401^n`. -/
theorem m04_disprove_universal_u3_controls_5ap (C : Nat) :
    ∃ n : Nat,
      U3_cyc7 n (cubicPhase7 n) = scalar7 ((637 ^ n : Nat) : Int) ∧
      U4_cyc7 n (cubicPhase7 n) = scalar7 ((16807 ^ n : Nat) : Int) ∧
      T5_cyc7 n (cubicPhase7 n) (cubicPhase7k 3 n) (cubicPhase7k 6 n) (cubicPhase7k 3 n) (cubicPhase7 n) = scalar7 ((49 ^ n : Nat) : Int) ∧
      C * 637 ^ n < 2401 ^ n := by
  refine ⟨C + 1, m04_f7n_cubic_phase_exact_u3_decay (C + 1), m04_f7n_cubic_phase_exact_u4_max (C + 1),
          m04_f7n_cubic_phase_exact_t5_max (C + 1), ?_⟩
  have h3_gt : ∀ k, k < 3 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ q ih =>
      rw [Nat.pow_succ]
      omega
  have hpow_le : ∀ k, 3 ^ k * 637 ^ k ≤ 2401 ^ k := by
    intro k
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have hlt : C < 3 ^ (C + 1) := by
    have := h3_gt (C + 1)
    omega
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))) (hpow_le (C + 1))

/-! ### Part 3: Supplementary Tightness, Normalization Baselines & All-Factor `U^3` Obstruction -/

/-- Every power `ζ_7^e` has exact unit modulus `ζ_7^e · conj(ζ_7^e) = 1`. -/
theorem zeta7Pow_unit_modulus (e : Nat) :
    c7Mul (zeta7Pow e) (c7Conj (zeta7Pow e)) = c7One :=
  zeta7Pow_unit_modulus_aux e

/-- Every cubic phase `g^k(x) = ζ_7^{k ∑ x_i^3}` is exact unit-modulus (1-bounded) pointwise. -/
theorem cubicPhase7k_unit_modulus (k n x : Nat) :
    c7Mul (cubicPhase7k k n x) (c7Conj (cubicPhase7k k n x)) = c7One :=
  zeta7Pow_unit_modulus_aux (k * cubicSum7 n x)

/-- Normalization baseline: `U^3` of the constant-1 function on `F_7^n` is `7^{4n} = 2401^n · 1`. -/
theorem U3_cyc7_const_one :
    ∀ n, U3_cyc7 n (fun _ => c7One) = scalar7 ((2401 ^ n : Nat) : Int)
  | 0 => by decide
  | n + 1 => by
    have h1d : U3_cyc7 1 (fun _ => c7One) = scalar7 2401 := by
      unfold U3_cyc7 U2_cyc7 deriv7
      simp only [Nat.pow_one]
      have h1 : c7Mul c7One (c7Conj c7One) = c7One := rfl
      simp only [h1, c7FinSum_const, c7Mul_comm _ c7One, c7One_mul,
        show c7Conj (scalar7 ((7 : Nat) : Int)) = scalar7 7 from rfl, scalar7_mul]
      decide
    have hfun : (fun _ : Nat => c7One) = (fun u => c7Mul ((fun _ => c7One) (u % 7)) ((fun _ => c7One) (u / 7))) := by
      funext _
      simp [c7One_mul]
    rw [hfun, U3_cyc7_tensor n (fun _ => c7One) (fun _ => c7One), h1d, U3_cyc7_const_one n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- Normalization baseline: `U^4` of the constant-1 function on `F_7^n` is `7^{5n} = 16807^n · 1`. -/
theorem U4_cyc7_const_one :
    ∀ n, U4_cyc7 n (fun _ => c7One) = scalar7 ((16807 ^ n : Nat) : Int)
  | 0 => by decide
  | n + 1 => by
    have h1d : U4_cyc7 1 (fun _ => c7One) = scalar7 16807 := by
      have h := U4_cyc7_1_cubic_k 0
      have heq : (fun x : Nat => zeta7Pow (0 * (x * x * x))) = (fun _ => c7One) := by
        funext x
        simp [zeta7Pow, c7One]
      rw [heq] at h
      exact h
    have hfun : (fun _ : Nat => c7One) = (fun u => c7Mul ((fun _ => c7One) (u % 7)) ((fun _ => c7One) (u / 7))) := by
      funext _
      simp [c7One_mul]
    rw [hfun, U4_cyc7_tensor n (fun _ => c7One) (fun _ => c7One), h1d, U4_cyc7_const_one n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- Normalization baseline: `T_5` of five constant-1 functions on `F_7^n` is `7^{2n} = 49^n · 1`. -/
theorem T5_cyc7_const_one (n : Nat) :
    T5_cyc7 n (fun _ => c7One) (fun _ => c7One) (fun _ => c7One) (fun _ => c7One) (fun _ => c7One) =
    scalar7 ((49 ^ n : Nat) : Int) := by
  unfold T5_cyc7
  simp only [c7FinSum_const, c7Mul_comm _ c7One, c7One_mul, scalar7_mul]
  congr 1
  have he : 49 ^ n = 7 ^ n * 7 ^ n := by rw [← Nat.mul_pow]
  rw [he, Int.natCast_mul]

/-- Every nonzero power `g^k` (`k % 7 ≠ 0`, in particular `g, g^3, g^6`) exhibits the exact same
    all-dimension exponential `U^3` decay `U3_cyc7 n (cubicPhase7k k n) = 637^n · 1`. -/
theorem m04_f7n_cubic_phase_k_exact_u3_decay (k : Nat) (hk : k % 7 ≠ 0) :
    ∀ n, U3_cyc7 n (cubicPhase7k k n) = scalar7 ((637 ^ n : Nat) : Int)
  | 0 => by
    unfold U3_cyc7 U2_cyc7 deriv7 cubicPhase7k cubicSum7
    simp [c7FinSum, c7Add, c7Mul, c7Conj, zeta7Pow, scalar7, c7Zero]
  | n + 1 => by
    have hfun : cubicPhase7k k (n + 1) =
        (fun u => c7Mul (zeta7Pow (k * ((u % 7) * (u % 7) * (u % 7)))) (cubicPhase7k k n (u / 7))) := by
      funext u
      simp only [cubicPhase7k, cubicSum7, Nat.mul_add]
      rw [← zeta7Pow_add]
    rw [hfun, U3_cyc7_tensor n (fun x => zeta7Pow (k * (x * x * x))) (cubicPhase7k k n),
        U3_cyc7_1_cubic_k k hk, m04_f7n_cubic_phase_k_exact_u3_decay k hk n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- Every power `g^k` achieves 100% maximal `U^4` norm `U4_cyc7 n (cubicPhase7k k n) = 16807^n · 1`. -/
theorem m04_f7n_cubic_phase_k_exact_u4_max (k : Nat) :
    ∀ n, U4_cyc7 n (cubicPhase7k k n) = scalar7 ((16807 ^ n : Nat) : Int)
  | 0 => by
    unfold U4_cyc7 U3_cyc7 U2_cyc7 deriv7 cubicPhase7k cubicSum7
    simp [c7FinSum, c7Add, c7Mul, c7Conj, zeta7Pow, scalar7, c7Zero]
  | n + 1 => by
    have hfun : cubicPhase7k k (n + 1) =
        (fun u => c7Mul (zeta7Pow (k * ((u % 7) * (u % 7) * (u % 7)))) (cubicPhase7k k n (u / 7))) := by
      funext u
      simp only [cubicPhase7k, cubicSum7, Nat.mul_add]
      rw [← zeta7Pow_add]
    rw [hfun, U4_cyc7_tensor n (fun x => zeta7Pow (k * (x * x * x))) (cubicPhase7k k n),
        U4_cyc7_1_cubic_k k, m04_f7n_cubic_phase_k_exact_u4_max k n, scalar7_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rfl

/-- Strengthened all-factor, all-exponent `U^3` obstruction: for EVERY constant `C` and exponent `r`,
    there exists a dimension `n` where ALL FIVE unit-modulus factors `(g, g^3, g^6, g^3, g)`
    simultaneously satisfy `U^3 = 637^n · 1` and `U^4 = 16807^n · 1`, achieve 100% maximal
    5-AP correlation `T_5 = 49^n · 1`, and beat any polynomial `U^3` control bound `C^r * 637^n < 2401^n`. -/
theorem m04_disprove_universal_poly_u3_controls_5ap (C r : Nat) :
    ∃ n : Nat,
      (∀ x, c7Mul (cubicPhase7 n x) (c7Conj (cubicPhase7 n x)) = c7One) ∧
      (∀ x, c7Mul (cubicPhase7k 3 n x) (c7Conj (cubicPhase7k 3 n x)) = c7One) ∧
      (∀ x, c7Mul (cubicPhase7k 6 n x) (c7Conj (cubicPhase7k 6 n x)) = c7One) ∧
      U3_cyc7 n (cubicPhase7 n) = scalar7 ((637 ^ n : Nat) : Int) ∧
      U3_cyc7 n (cubicPhase7k 3 n) = scalar7 ((637 ^ n : Nat) : Int) ∧
      U3_cyc7 n (cubicPhase7k 6 n) = scalar7 ((637 ^ n : Nat) : Int) ∧
      U4_cyc7 n (cubicPhase7 n) = scalar7 ((16807 ^ n : Nat) : Int) ∧
      T5_cyc7 n (cubicPhase7 n) (cubicPhase7k 3 n) (cubicPhase7k 6 n) (cubicPhase7k 3 n) (cubicPhase7 n) =
        scalar7 ((49 ^ n : Nat) : Int) ∧
      C ^ r * 637 ^ n < 2401 ^ n := by
  obtain ⟨n, hu3, hu4, ht5, hlt⟩ := m04_disprove_universal_u3_controls_5ap (C ^ r)
  exact ⟨n,
    fun x => zeta7Pow_unit_modulus (cubicSum7 n x),
    fun x => cubicPhase7k_unit_modulus 3 n x,
    fun x => cubicPhase7k_unit_modulus 6 n x,
    hu3,
    m04_f7n_cubic_phase_k_exact_u3_decay 3 (by omega) n,
    m04_f7n_cubic_phase_k_exact_u3_decay 6 (by omega) n,
    hu4, ht5, hlt⟩

end Erdos142.M04F7nCubicU3Obstruction
