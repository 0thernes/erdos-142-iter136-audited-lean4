set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Module M071 — Certified Finite-Arena Meta-Falsifier & Three Constructive Counterexamples (OP-20)

- **Original atlas filename:** `OP20_MetaFalsifier_AxiomCore.lean`
- **Namespace:** `Erdos142.OP20MetaFalsifier`
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID `0009-0006-8168-9648`)
- **Audit status:** `VERIFIED_ORIGINAL_STATEMENTS` (zero-Mathlib Lean 4.36.0 Core)
- **Epistemic class:** `D_Refutation`

## Provenance & Honest Verification Scope

Erdős Problem #142 remains **OPEN** worldwide; nothing in this module claims an
asymptotic formula for `r_k(N)` or resolves the open conjecture.

**Raw-vs-audited distinction:** Module M071 was one of the **3/131** unedited raw
draft extracts in the corpus that already compiled cleanly under Lean 4.36.0 Core
(5 original theorems, standard axioms only, complete kernel proofs). No mathematical
defects were found in any of the 5 original theorem statements. This audited version
adds compiler hygiene (`autoImplicit = false`, `relaxedAutoImplicit = false`), removes
trailing axiom-printing commands so the automated harness audits every public theorem
uniformly, preserves all 5 original theorem statements verbatim without weakening, and
strengthens each component with algebraic foundations, Prop-level reflections,
nontrivial and bidirectional counterexamples, and end-to-end instantiation of the
`ArenaFalsifier` / `PipelineVerdict` machinery on all three concrete refutations.

**Exact formal boundary (what IS proved in standalone zero-Mathlib Lean 4.36.0 Core):**
1. **Part 1 (Meta-falsification & verdict pipeline algebra):** Verbatim preservation
   of `ArenaFalsifier`, `meta_falsifier_sound_refutes_universal`, `PipelineVerdict`,
   and `meta_pipeline_sound_composition`, extended with certified single-witness
   (`runArenaFalsifier`), finite-list (`runArenaSearch`), and disjunction
   (`arenaFalsifierOr`) combinators together with soundness, completeness on lists
   containing a flagged witness, and non-fabrication (`never_proved`) guarantees.
2. **Part 2 (Trap 1 quadric 4-AP non-uniformity on `F_5^2`):** Verbatim preservation
   of `op20_refute_4ap_uniformity_trap1_f5_2` (`|Q| = 13`, `T_4(Q) = 69`,
   `625 * 69 = 43125 > 28561 = 13^4`), abelian exponent-5 group axioms for `f5_2Add`,
   and the exact universal decomposition `f5_2Count4AP A = f5_2Card A + f5_2CountNontriv4AP A`.
   While the original `f5_2Count4AP` includes degenerate `d = 0` progressions (so
   singletons also violate `625 * T_4(A) <= |A|^4`), we additionally prove that
   `f5SqQuadric` strictly violates the **nontrivial** (`d ≠ 0`) upper-uniformity bound
   (`T_4^{nt}(Q) = 56`, `625 * 56 = 35000 > 28561 = 13^4`), while its complement
   `f5SqQuadricComp` (`|Q^c| = 12`, `T_4(Q^c) = 20`, `T_4^{nt}(Q^c) = 8`) strictly
   violates the **lower-uniformity** bound `(f5_2Card A)^4 <= 625 * T_4(A)` both with
   and without `d = 0` (`20736 > 12500 > 5000`).
3. **Part 3 (Rényi-2 strong subadditivity / submodularity refutation on `{0, 1}^3`):**
   Verbatim preservation of `op20_refute_renyi2_submodularity_4pt`
   (`E_2(X,Y,Z) * E_2(Z) = 7 * 17 = 119 < 121 = 11 * 11 = E_2(X,Z) * E_2(Y,Z)`),
   exact equivalence between flat and nested `{0, 1}^3` collision-energy sums, exact
   equality on all product distributions `w(x,y,z) = a(x)*b(y)*c(z)`, positive-mass
   refutation (`M = 5`, 4-point support), a uniform `0-1` 4-point refutation
   (`E_2(X,Y,Z) * E_2(Z) = 4 * 8 = 32 < 36 = 6 * 6`), and a constant-`Z` refutation
   of unconditional binary Rényi-2 subadditivity (`6 * 16 = 96 < 100 = 10 * 10`).
4. **Part 4 (`k = 5` popular common differences refutation on `Z/23Z`):** Verbatim
   preservation of `op20_refute_k5_popular_diff_z23` (`|A| = 10`, zero 5-APs for all
   `0 < d < 23`), Prop-level universal reflection to modular 5-AP-freeness in `Z/23Z`
   and integer 5-AP-freeness in `{0..22}`, central negation symmetry `-A = A`, and
   refutation of any positive popular-difference threshold `c > 0` at density `> 2/5`.
5. **Part 5 (Certified pipeline instantiations):** Concrete `ArenaFalsifier`
   structures for all three counterexample families, wired through
   `meta_falsifier_sound_refutes_universal` and `runArenaFalsifier` to emit
   kernel-certified `PipelineVerdict.refuted` verdicts.

**What is NOT proved here:** Part 1 certifies only the logical soundness of the
falsifier/verdict wrapper once `hsound` is proved, not automatic correctness of
unverified external heuristics. Parts 2–4 prove finite-arena refutations on `F_5^2`,
`{0, 1}^3`, and `Z/23Z`; they do **not** formalize Gowers's asymptotic `U^3` inverse
theory on `F_5^n`, general-alphabet Shannon/Rényi inequalities, the asymptotic
Bergelson–Host–Kra (2005) failure of `k = 5` popular common differences for large
`N`, or Erdős Problem #142.
-/

namespace Erdos142.OP20MetaFalsifier

/-! ### Part 1: Certified Concept-Invention -> Arena Falsifier -> Soundness Pipeline Algebra -/

/-- A decidable finite-arena falsification test for a universal conjecture `∀ w : W, PropC w`. -/
structure ArenaFalsifier (W : Type) (PropC : W → Prop) where
  checkRefutes : W → Bool
  hsound       : ∀ w, checkRefutes w = true → ¬ PropC w

/-- **MAIN OP-20 THEOREM 1A (CONSTRUCTIVE SOUNDNESS OF FINITE-ARENA FALSIFICATION)**:
    If a sound arena falsifier flags ANY witness `w0`, then the universal conjecture `∀ w, PropC w` is FALSE! -/
theorem meta_falsifier_sound_refutes_universal {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) (w0 : W) (hflag : F.checkRefutes w0 = true) :
    ¬ (∀ w, PropC w) :=
  fun hall => F.hsound w0 hflag (hall w0)

/-- A certified discovery pipeline combining an arena falsifier suite with a sound kernel checker. -/
inductive PipelineVerdict (Goal : Prop) where
  | refuted (h : ¬ Goal) : PipelineVerdict Goal
  | proved  (h : Goal)   : PipelineVerdict Goal
  | openCandidate        : PipelineVerdict Goal

/-- **MAIN OP-20 THEOREM 1B (EXACT PIPELINE SOUNDNESS COMPOSITION)**:
    Every non-open verdict emitted by a certified pipeline is backed by a constructive proof or refutation! -/
theorem meta_pipeline_sound_composition {Goal : Prop} (v : PipelineVerdict Goal) :
    match v with
    | PipelineVerdict.refuted _ => ¬ Goal
    | PipelineVerdict.proved _  => Goal
    | PipelineVerdict.openCandidate => True := by
  cases v with
  | refuted h => exact h
  | proved h  => exact h
  | openCandidate => trivial

/-- Execute a certified `ArenaFalsifier` on a single witness `w0`, emitting a certified
    `PipelineVerdict` (`refuted` if flagged, otherwise `openCandidate`). -/
def runArenaFalsifier {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) (w0 : W) : PipelineVerdict (∀ w, PropC w) :=
  if h : F.checkRefutes w0 = true then
    PipelineVerdict.refuted (meta_falsifier_sound_refutes_universal F w0 h)
  else
    PipelineVerdict.openCandidate

/-- Execute a certified `ArenaFalsifier` sequentially over a finite candidate witness list. -/
def runArenaSearch {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) : List W → PipelineVerdict (∀ w, PropC w)
  | [] => PipelineVerdict.openCandidate
  | w :: ws =>
    if h : F.checkRefutes w = true then
      PipelineVerdict.refuted (meta_falsifier_sound_refutes_universal F w h)
    else
      runArenaSearch F ws

/-- Disjunction combinator: combining two sound falsifiers for the same predicate `PropC`
    produces a sound composite falsifier. -/
def arenaFalsifierOr {W : Type} {PropC : W → Prop}
    (F1 F2 : ArenaFalsifier W PropC) : ArenaFalsifier W PropC where
  checkRefutes w := F1.checkRefutes w || F2.checkRefutes w
  hsound w h := by
    cases h1 : F1.checkRefutes w with
    | true => exact F1.hsound w h1
    | false =>
      rw [h1] at h
      exact F2.hsound w h

/-- Exact flagging equivalence for the composite falsifier `arenaFalsifierOr`. -/
theorem arenaFalsifierOr_flags_iff {W : Type} {PropC : W → Prop}
    (F1 F2 : ArenaFalsifier W PropC) (w : W) :
    (arenaFalsifierOr F1 F2).checkRefutes w = true ↔
    F1.checkRefutes w = true ∨ F2.checkRefutes w = true :=
  Iff.of_eq (Bool.or_eq_true (F1.checkRefutes w) (F2.checkRefutes w))

/-- When `w0` is flagged, `runArenaFalsifier` returns a certified `refuted` verdict. -/
theorem runArenaFalsifier_eq_refuted {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) (w0 : W) (hflag : F.checkRefutes w0 = true) :
    runArenaFalsifier F w0 =
      PipelineVerdict.refuted (meta_falsifier_sound_refutes_universal F w0 hflag) := by
  unfold runArenaFalsifier
  split
  · rfl
  · contradiction

/-- A falsifier-only single-witness runner never fabricates a `proved` verdict. -/
theorem runArenaFalsifier_never_proved {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) (w0 : W) (hp : ∀ w, PropC w) :
    runArenaFalsifier F w0 ≠ PipelineVerdict.proved hp := by
  unfold runArenaFalsifier
  split <;> intro h <;> cases h

/-- Completeness of `runArenaSearch`: if any witness in `ws` is flagged by `F`, the search
    returns a certified `PipelineVerdict.refuted` verdict. -/
theorem runArenaSearch_complete {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) :
    ∀ ws : List W, (∃ w, w ∈ ws ∧ F.checkRefutes w = true) →
      ∃ h : ¬ (∀ w, PropC w), runArenaSearch F ws = PipelineVerdict.refuted h
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | w :: ws, ⟨w0, hmem, hflag⟩ => by
    unfold runArenaSearch
    split
    · rename_i hw
      exact ⟨meta_falsifier_sound_refutes_universal F w hw, rfl⟩
    · rename_i hw
      cases hmem with
      | head => exact absurd hflag hw
      | tail _ htail => exact runArenaSearch_complete F ws ⟨w0, htail, hflag⟩

/-- A falsifier-only list search runner never fabricates a `proved` verdict. -/
theorem runArenaSearch_never_proved {W : Type} {PropC : W → Prop}
    (F : ArenaFalsifier W PropC) :
    ∀ (ws : List W) (hp : ∀ w, PropC w),
      runArenaSearch F ws ≠ PipelineVerdict.proved hp
  | [], _ => by
    unfold runArenaSearch
    intro h
    cases h
  | w :: ws, hp => by
    unfold runArenaSearch
    split
    · intro h
      cases h
    · exact runArenaSearch_never_proved F ws hp

/-! ### Part 2: Pure-Kernel Finite-Arena Evaluators & Refutation #1 — Trap 1 Quadric on `F_5^2` -/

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
  | 0 => rfl
  | k + 1 => by
    simp only [natFinSum]
    rw [natFinSum_add f g k]
    omega

/-- A finite sum of natural numbers vanishes if and only if every term vanishes. -/
theorem natFinSum_eq_zero_iff (f : Nat → Nat) :
    ∀ k, natFinSum f k = 0 ↔ ∀ i, i < k → f i = 0
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1 => by
    simp only [natFinSum]
    constructor
    · intro h i hi
      have hsum : natFinSum f k = 0 := by omega
      have hlast : f k = 0 := by omega
      by_cases heq : i = k
      · subst heq
        exact hlast
      · exact (natFinSum_eq_zero_iff f k).mp hsum i (by omega)
    · intro hall
      have hsum : natFinSum f k = 0 :=
        (natFinSum_eq_zero_iff f k).mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have hlast : f k = 0 := hall k (Nat.lt_succ_self k)
      omega

/-- Splitting off the `i = 0` term from `natFinSum f (k + 1)`. -/
theorem natFinSum_split_first (f : Nat → Nat) :
    ∀ k, natFinSum f (k + 1) = f 0 + natFinSum (fun i => f (i + 1)) k
  | 0 => by simp [natFinSum]
  | k + 1 => by
    have ih := natFinSum_split_first f k
    simp only [natFinSum] at ih ⊢
    omega

/-- Trap 1 Quadric on `F_5^2`: `x = (x0, x1)` encoded as `x0 + 5 * x1 < 25`. -/
def f5SqQuadric (u : Nat) : Bool :=
  let x0 := u % 5
  let x1 := u / 5
  let q := (x0 * x0 + x1 * x1) % 5
  q == 0 || q == 1

def f5_2Add (u v : Nat) : Nat :=
  ((u % 5 + v % 5) % 5) + 5 * ((u / 5 + v / 5) % 5)

def f5_2Card (A : Nat → Bool) : Nat :=
  natFinSum (fun u => if A u then 1 else 0) 25

def f5_2Count4AP (A : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun d =>
    let x1 := f5_2Add x d
    let x2 := f5_2Add x1 d
    let x3 := f5_2Add x2 d
    if A x && A x1 && A x2 && A x3 then 1 else 0) 25) 25

/-- **MAIN OP-20 THEOREM 2 (MACHINE-CHECKED REFUTATION #1 — TRAP 1 QUADRIC ON `F_5^2`)**:
    `f5SqQuadric` has `|Q| = 13` and `T_4(Q) = 69`, proving `25^2 * T_4(Q) = 43125 > 28561 = |Q|^4`!
    Constructively refutes the naive conjecture `∀ A ⊆ F_5^2, 625 * T_4(A) <= |A|^4`! -/
theorem op20_refute_4ap_uniformity_trap1_f5_2 :
    f5_2Card f5SqQuadric = 13 ∧
    f5_2Count4AP f5SqQuadric = 69 ∧
    ¬ (∀ A : Nat → Bool, 625 * f5_2Count4AP A <= (f5_2Card A) ^ 4) := by
  have h1 : f5_2Card f5SqQuadric = 13 := by decide
  have h2 : f5_2Count4AP f5SqQuadric = 69 := by decide
  refine ⟨h1, h2, ?_⟩
  intro hall
  have hbad := hall f5SqQuadric
  rw [h1, h2] at hbad
  omega

/-- First coordinate projection of `f5_2Add`. -/
theorem f5_2Add_mod5 (u v : Nat) : f5_2Add u v % 5 = (u % 5 + v % 5) % 5 := by
  unfold f5_2Add
  omega

/-- Second coordinate projection of `f5_2Add`. -/
theorem f5_2Add_div5 (u v : Nat) : f5_2Add u v / 5 = (u / 5 + v / 5) % 5 := by
  unfold f5_2Add
  omega

/-- Closure of `f5_2Add` on the canonical 25-element domain `{0..24} ≅ F_5^2`. -/
theorem f5_2Add_lt (u v : Nat) : f5_2Add u v < 25 := by
  unfold f5_2Add
  omega

/-- Right identity of `f5_2Add` on `{0..24}`. -/
theorem f5_2Add_zero_right (u : Nat) (hu : u < 25) : f5_2Add u 0 = u := by
  unfold f5_2Add
  omega

/-- Commutativity of `f5_2Add`. -/
theorem f5_2Add_comm (u v : Nat) : f5_2Add u v = f5_2Add v u := by
  unfold f5_2Add
  have h1 : (u % 5 + v % 5) % 5 = (v % 5 + u % 5) % 5 := by omega
  have h2 : (u / 5 + v / 5) % 5 = (v / 5 + u / 5) % 5 := by omega
  omega

/-- Coordinate extensionality mod 5 / div 5 (used on `{0..24} ≅ F_5^2`). -/
theorem f5_2_eq_iff (a b : Nat) :
    a = b ↔ a % 5 = b % 5 ∧ a / 5 = b / 5 := by
  omega

/-- Associativity of `f5_2Add` on `{0..24}` (confirming `F_5^2` abelian group structure). -/
theorem f5_2Add_assoc (u v w : Nat) :
    f5_2Add (f5_2Add u v) w = f5_2Add u (f5_2Add v w) := by
  rw [f5_2_eq_iff]
  simp only [f5_2Add_mod5, f5_2Add_div5]
  omega

/-- Exponent-5 law of `F_5^2`: adding any element to itself 5 times yields `0`. -/
theorem f5_2Add_five_eq_zero (u : Nat) :
    f5_2Add (f5_2Add (f5_2Add (f5_2Add u u) u) u) u = 0 := by
  rw [f5_2_eq_iff]
  simp only [f5_2Add_mod5, f5_2Add_div5]
  omega

/-- Count of **nontrivial** (`d ≠ 0`) 4-APs `(x, x+d, x+2d, x+3d)` in `A ⊆ F_5^2`. -/
def f5_2CountNontriv4AP (A : Nat → Bool) : Nat :=
  natFinSum (fun x => natFinSum (fun d' =>
    let d := d' + 1
    let x1 := f5_2Add x d
    let x2 := f5_2Add x1 d
    let x3 := f5_2Add x2 d
    if A x && A x1 && A x2 && A x3 then 1 else 0) 24) 25

/-- Exact universal decomposition separating the `|A|` degenerate (`d = 0`) 4-APs from
    the nontrivial (`d ≠ 0`) 4-APs for EVERY subset `A ⊆ F_5^2`. -/
theorem f5_2Count4AP_eq_card_add_nontriv (A : Nat → Bool) :
    f5_2Count4AP A = f5_2Card A + f5_2CountNontriv4AP A := by
  unfold f5_2Count4AP f5_2Card f5_2CountNontriv4AP
  have hinner : ∀ x, x < 25 →
      natFinSum (fun d =>
        let x1 := f5_2Add x d
        let x2 := f5_2Add x1 d
        let x3 := f5_2Add x2 d
        if A x && A x1 && A x2 && A x3 then 1 else 0) 25 =
      (if A x then 1 else 0) +
      natFinSum (fun d' =>
        let d := d' + 1
        let x1 := f5_2Add x d
        let x2 := f5_2Add x1 d
        let x3 := f5_2Add x2 d
        if A x && A x1 && A x2 && A x3 then 1 else 0) 24 := by
    intro x hx
    rw [natFinSum_split_first _ 24]
    have hx0 : f5_2Add x 0 = x := f5_2Add_zero_right x hx
    simp only [hx0]
    cases A x <;> rfl
  rw [natFinSum_congr 25 hinner, natFinSum_add]

/-- Strengthened Trap 1 upper-uniformity refutation: even after removing all 13 degenerate
    `d = 0` progressions, `f5SqQuadric` has `T_4^{nt}(Q) = 56`, proving
    `625 * 56 = 35000 > 28561 = 13^4`! -/
theorem op20_refute_4ap_nontriv_upper_trap1_f5_2 :
    f5_2Card f5SqQuadric = 13 ∧
    f5_2CountNontriv4AP f5SqQuadric = 56 ∧
    ¬ (∀ A : Nat → Bool, 625 * f5_2CountNontriv4AP A <= (f5_2Card A) ^ 4) := by
  have h1 : f5_2Card f5SqQuadric = 13 := by decide
  have h2 : f5_2CountNontriv4AP f5SqQuadric = 56 := by decide
  refine ⟨h1, h2, ?_⟩
  intro hall
  have hbad := hall f5SqQuadric
  rw [h1, h2] at hbad
  omega

/-- Exact complement of `f5SqQuadric` in `F_5^2`: `{x : (x0^2 + x1^2) % 5 ∈ {2, 3, 4}}`. -/
def f5SqQuadricComp (u : Nat) : Bool := !(f5SqQuadric u)

/-- Bidirectional Trap 1 lower-uniformity refutation: `f5SqQuadricComp` has `|Q^c| = 12`,
    `T_4(Q^c) = 20`, and `T_4^{nt}(Q^c) = 8`, proving `12^4 = 20736 > 12500 = 625 * 20`
    and `20736 > 5000 = 625 * 8`, constructively refuting lower 4-AP uniformity in `F_5^2`
    both with and without degenerate `d = 0` progressions. -/
theorem op20_refute_4ap_lower_uniformity_trap1_f5_2 :
    f5_2Card f5SqQuadricComp = 12 ∧
    f5_2Count4AP f5SqQuadricComp = 20 ∧
    f5_2CountNontriv4AP f5SqQuadricComp = 8 ∧
    ¬ (∀ A : Nat → Bool, (f5_2Card A) ^ 4 <= 625 * f5_2Count4AP A) ∧
    ¬ (∀ A : Nat → Bool, (f5_2Card A) ^ 4 <= 625 * f5_2CountNontriv4AP A) := by
  have h1 : f5_2Card f5SqQuadricComp = 12 := by decide
  have h2 : f5_2Count4AP f5SqQuadricComp = 20 := by decide
  have h3 : f5_2CountNontriv4AP f5SqQuadricComp = 8 := by decide
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro hall
    have hbad := hall f5SqQuadricComp
    rw [h1, h2] at hbad
    omega
  · intro hall
    have hbad := hall f5SqQuadricComp
    rw [h1, h3] at hbad
    omega

/-! ### Part 3: Machine-Checked Refutation #2 — Naive Rényi-2 Submodularity (`S2` Trap) -/

/-- Joint integer mass table `w : Fin 8 → Nat` on `(x, y, z) ∈ {0, 1}^3` (`idx = 4*x + 2*y + z`). -/
def renyi2E_XYZ (w : Nat → Nat) : Nat :=
  natFinSum (fun i => w i * w i) 8

def renyi2E_Z (w : Nat → Nat) : Nat :=
  natFinSum (fun z =>
    let s := natFinSum (fun x => natFinSum (fun y => w (4 * x + 2 * y + z)) 2) 2
    s * s) 2

def renyi2E_XZ (w : Nat → Nat) : Nat :=
  natFinSum (fun x => natFinSum (fun z =>
    let s := natFinSum (fun y => w (4 * x + 2 * y + z)) 2
    s * s) 2) 2

def renyi2E_YZ (w : Nat → Nat) : Nat :=
  natFinSum (fun y => natFinSum (fun z =>
    let s := natFinSum (fun x => w (4 * x + 2 * y + z)) 2
    s * s) 2) 2

/-- Minimal 4-point witness `w(0,0,0)=2, w(0,1,0)=1, w(1,0,0)=1, w(1,1,1)=1` on `{0, 1}^3`! -/
def renyi2CounterW (i : Nat) : Nat :=
  if i == 0 then 2 else if i == 2 || i == 4 || i == 7 then 1 else 0

/-- **MAIN OP-20 THEOREM 3 (MACHINE-CHECKED REFUTATION #2 — NAIVE RÉNYI-2 SUBMODULARITY)**:
    `E_2(X,Y,Z) * E_2(Z) = 7 * 17 = 119 < 121 = 11 * 11 = E_2(X,Z) * E_2(Y,Z)`!
    Constructively refutes `∀ w, E_2(X,Z) * E_2(Y,Z) <= E_2(X,Y,Z) * E_2(Z)`! -/
theorem op20_refute_renyi2_submodularity_4pt :
    renyi2E_XYZ renyi2CounterW = 7 ∧
    renyi2E_Z renyi2CounterW = 17 ∧
    renyi2E_XZ renyi2CounterW = 11 ∧
    renyi2E_YZ renyi2CounterW = 11 ∧
    ¬ (∀ w : Nat → Nat, renyi2E_XZ w * renyi2E_YZ w <= renyi2E_XYZ w * renyi2E_Z w) := by
  have h1 : renyi2E_XYZ renyi2CounterW = 7 := by decide
  have h2 : renyi2E_Z renyi2CounterW = 17 := by decide
  have h3 : renyi2E_XZ renyi2CounterW = 11 := by decide
  have h4 : renyi2E_YZ renyi2CounterW = 11 := by decide
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hall
  have hbad := hall renyi2CounterW
  rw [h1, h2, h3, h4] at hbad
  omega

/-- Total probability mass (unnormalized) of a mass table `w` on `{0, 1}^3`. -/
def renyi2TotalMass (w : Nat → Nat) : Nat := natFinSum w 8

/-- Number of nonzero support points of `w` in `{0, 1}^3`. -/
def renyi2SupportCard (w : Nat → Nat) : Nat :=
  natFinSum (fun i => if w i == 0 then 0 else 1) 8

/-- Indexing consistency check: `renyi2E_XYZ w` equals the nested `{0, 1}^3` sum
    over `idx = 4*x + 2*y + z`. -/
theorem renyi2E_XYZ_eq_tripleSum (w : Nat → Nat) :
    renyi2E_XYZ w =
      natFinSum (fun x => natFinSum (fun y => natFinSum (fun z =>
        w (4 * x + 2 * y + z) * w (4 * x + 2 * y + z)) 2) 2) 2 := by
  simp only [renyi2E_XYZ, natFinSum]
  grind

/-- Positive sanity check: on every independent product distribution
    `w(x, y, z) = a(x) * b(y) * c(z)` over `{0, 1}^3`, Rényi-2 strong subadditivity holds
    with exact equality `E_2(X,Z) * E_2(Y,Z) = E_2(X,Y,Z) * E_2(Z)`. -/
theorem renyi2_submod_eq_on_product (a b c : Nat → Nat) :
    let w : Nat → Nat := fun i => a (i / 4) * b ((i / 2) % 2) * c (i % 2)
    renyi2E_XZ w * renyi2E_YZ w = renyi2E_XYZ w * renyi2E_Z w := by
  simp only [renyi2E_XZ, renyi2E_YZ, renyi2E_XYZ, renyi2E_Z, natFinSum]
  grind

/-- Non-degeneracy strengthening: `renyi2CounterW` has strictly positive mass `5` on `4`
    support points, refuting Rényi-2 submodularity over genuine normalized probability
    distributions (`M > 0`, where `M^4` cancels identically). -/
theorem op20_refute_renyi2_submod_pos_mass :
    renyi2TotalMass renyi2CounterW = 5 ∧
    renyi2SupportCard renyi2CounterW = 4 ∧
    ¬ (∀ w : Nat → Nat, 0 < renyi2TotalMass w →
        renyi2E_XZ w * renyi2E_YZ w <= renyi2E_XYZ w * renyi2E_Z w) := by
  have hm : renyi2TotalMass renyi2CounterW = 5 := by decide
  have hs : renyi2SupportCard renyi2CounterW = 4 := by decide
  have h1 : renyi2E_XYZ renyi2CounterW = 7 := by decide
  have h2 : renyi2E_Z renyi2CounterW = 17 := by decide
  have h3 : renyi2E_XZ renyi2CounterW = 11 := by decide
  have h4 : renyi2E_YZ renyi2CounterW = 11 := by decide
  refine ⟨hm, hs, ?_⟩
  intro hall
  have hbad := hall renyi2CounterW (by omega)
  rw [h1, h2, h3, h4] at hbad
  omega

/-- Uniform (`0-1` indicator) 4-point witness on `{0, 1}^3`:
    `{(0,0,0), (0,0,1), (0,1,1), (1,0,0)}` (balanced `Z`-marginals `2, 2`). -/
def renyi2UniformCounterW (i : Nat) : Nat :=
  if i == 0 || i == 1 || i == 3 || i == 4 then 1 else 0

/-- Uniform-distribution refutation: even restricted to `0-1` uniform distributions on
    nonempty subsets of `{0, 1}^3`, Rényi-2 strong subadditivity fails
    (`E_2(X,Z) * E_2(Y,Z) = 6 * 6 = 36 > 32 = 4 * 8 = E_2(X,Y,Z) * E_2(Z)`). -/
theorem op20_refute_renyi2_submod_uniform_01 :
    renyi2TotalMass renyi2UniformCounterW = 4 ∧
    (∀ i : Fin 8, renyi2UniformCounterW i.val <= 1) ∧
    renyi2E_XYZ renyi2UniformCounterW = 4 ∧
    renyi2E_Z renyi2UniformCounterW = 8 ∧
    renyi2E_XZ renyi2UniformCounterW = 6 ∧
    renyi2E_YZ renyi2UniformCounterW = 6 ∧
    ¬ (∀ w : Nat → Nat, 0 < renyi2TotalMass w → (∀ i : Fin 8, w i.val <= 1) →
        renyi2E_XZ w * renyi2E_YZ w <= renyi2E_XYZ w * renyi2E_Z w) := by
  have hm : renyi2TotalMass renyi2UniformCounterW = 4 := by decide
  have h01 : ∀ i : Fin 8, renyi2UniformCounterW i.val <= 1 := by decide
  have h1 : renyi2E_XYZ renyi2UniformCounterW = 4 := by decide
  have h2 : renyi2E_Z renyi2UniformCounterW = 8 := by decide
  have h3 : renyi2E_XZ renyi2UniformCounterW = 6 := by decide
  have h4 : renyi2E_YZ renyi2UniformCounterW = 6 := by decide
  refine ⟨hm, h01, h1, h2, h3, h4, ?_⟩
  intro hall
  have hbad := hall renyi2UniformCounterW (by omega) h01
  rw [h1, h2, h3, h4] at hbad
  omega

/-- Constant-`Z` (`z = 0`) witness `w(0,0,0)=2, w(0,1,0)=1, w(1,0,0)=1` of total mass `4`:
    shows Rényi-2 entropy already fails unconditional binary subadditivity
    `H_2(X, Y) <= H_2(X) + H_2(Y)` (`E_2(X) * E_2(Y) = 100 > 96 = 6 * 16 = E_2(X,Y) * M^2`). -/
def renyi2UncondCounterW (i : Nat) : Nat :=
  if i == 0 then 2 else if i == 2 || i == 4 then 1 else 0

theorem op20_refute_renyi2_uncond_subadditivity :
    renyi2TotalMass renyi2UncondCounterW = 4 ∧
    renyi2E_XYZ renyi2UncondCounterW = 6 ∧
    renyi2E_Z renyi2UncondCounterW = 16 ∧
    renyi2E_XZ renyi2UncondCounterW = 10 ∧
    renyi2E_YZ renyi2UncondCounterW = 10 ∧
    renyi2E_XYZ renyi2UncondCounterW * renyi2E_Z renyi2UncondCounterW <
      renyi2E_XZ renyi2UncondCounterW * renyi2E_YZ renyi2UncondCounterW := by
  decide

/-! ### Part 4: Machine-Checked Refutation #3 — `k = 5` Popular Common Differences (`B02` / Trap 7) -/

/-- Quadratic-residue 5-AP-free witness `A ⊆ Z/23Z`: `{x < 23 : x^2 % 23 ∈ {1, 2, 3, 4, 8}}` (`|A| = 10`). -/
def z23QuadWitness (x : Nat) : Bool :=
  let r := (x * x) % 23
  r == 1 || r == 2 || r == 3 || r == 4 || r == 8

def cardZ (N : Nat) (A : Nat → Bool) : Nat := natFinSum (fun x => if A x then 1 else 0) N

def count5APStepZ (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  natFinSum (fun x =>
    if A x && A ((x + d) % N) && A ((x + 2 * d) % N) && A ((x + 3 * d) % N) && A ((x + 4 * d) % N) then 1 else 0) N

/-- **MAIN OP-20 THEOREM 4 (MACHINE-CHECKED REFUTATION #3 — UNIVERSAL `k = 5` POPULAR DIFFERENCES ON `Z/23Z`)**:
    `z23QuadWitness` has `|A| = 10` (`43.5%` density) and ZERO nontrivial 5-APs for every `0 < d < 23`,
    constructively refuting `∀ A ⊆ Z/23Z, |A| > 0 → ∃ d ∈ {1..22}, count5APStepZ 23 A d * 23^4 >= |A|^5`! -/
theorem op20_refute_k5_popular_diff_z23 :
    cardZ 23 z23QuadWitness = 10 ∧
    (∀ d : Fin 23, 0 < d.val → count5APStepZ 23 z23QuadWitness d.val = 0) ∧
    ¬ (∀ A : Nat → Bool, 0 < cardZ 23 A →
        ∃ d, 0 < d ∧ d < 23 ∧ (cardZ 23 A) ^ 5 <= count5APStepZ 23 A d * 23 ^ 4) := by
  have hcard : cardZ 23 z23QuadWitness = 10 := by decide
  have hzero : ∀ d : Fin 23, 0 < d.val → count5APStepZ 23 z23QuadWitness d.val = 0 := by decide
  refine ⟨hcard, hzero, ?_⟩
  intro hall
  match hall z23QuadWitness (by omega) with
  | ⟨d, hd_pos, hd_lt, hge⟩ =>
    have hz := hzero ⟨d, hd_lt⟩ hd_pos
    rw [hcard, hz] at hge
    omega

/-- Prop-level reflection of `count5APStepZ N A d = 0`: the step-`d` 5-AP count vanishes
    if and only if no `x < N` initiates a modular 5-AP of step `d` inside `A`. -/
theorem count5APStepZ_eq_zero_iff (N : Nat) (A : Nat → Bool) (d : Nat) :
    count5APStepZ N A d = 0 ↔
    ∀ x, x < N →
      ¬ (A x = true ∧ A ((x + d) % N) = true ∧ A ((x + 2 * d) % N) = true ∧
         A ((x + 3 * d) % N) = true ∧ A ((x + 4 * d) % N) = true) := by
  unfold count5APStepZ
  rw [natFinSum_eq_zero_iff]
  constructor
  · intro h x hx h5
    have h0 := h x hx
    rcases h5 with ⟨h0a, h1a, h2a, h3a, h4a⟩
    simp [h0a, h1a, h2a, h3a, h4a] at h0
  · intro h x hx
    have hnot := h x hx
    by_cases hcond :
        (A x && A ((x + d) % N) && A ((x + 2 * d) % N) &&
         A ((x + 3 * d) % N) && A ((x + 4 * d) % N)) = true
    · exfalso
      cases ha0 : A x <;>
      cases ha1 : A ((x + d) % N) <;>
      cases ha2 : A ((x + 2 * d) % N) <;>
      cases ha3 : A ((x + 3 * d) % N) <;>
      cases ha4 : A ((x + 4 * d) % N)
      all_goals simp_all
    · simp [hcond]

/-- Universal Prop-level modular 5-AP-freeness of `z23QuadWitness` in `Z/23Z`. -/
theorem z23QuadWitness_no_nontriv_5ap_mod :
    ∀ x d : Nat, x < 23 → 0 < d → d < 23 →
      ¬ (z23QuadWitness x = true ∧
         z23QuadWitness ((x + d) % 23) = true ∧
         z23QuadWitness ((x + 2 * d) % 23) = true ∧
         z23QuadWitness ((x + 3 * d) % 23) = true ∧
         z23QuadWitness ((x + 4 * d) % 23) = true) := by
  intro x d hx hd_pos hd_lt
  have hzero : ∀ d' : Fin 23, 0 < d'.val → count5APStepZ 23 z23QuadWitness d'.val = 0 := by decide
  exact (count5APStepZ_eq_zero_iff 23 z23QuadWitness d).mp (hzero ⟨d, hd_lt⟩ hd_pos) x hx

/-- Corollary: `z23QuadWitness` contains no nontrivial integer 5-AP inside `{0..22}` either. -/
theorem z23QuadWitness_no_nontriv_5ap_nat :
    ∀ x d : Nat, 0 < d → x + 4 * d < 23 →
      ¬ (z23QuadWitness x = true ∧
         z23QuadWitness (x + d) = true ∧
         z23QuadWitness (x + 2 * d) = true ∧
         z23QuadWitness (x + 3 * d) = true ∧
         z23QuadWitness (x + 4 * d) = true) := by
  intro x d hd_pos hbound
  have hx : x < 23 := by omega
  have hd_lt : d < 23 := by omega
  have h1 : (x + d) % 23 = x + d := Nat.mod_eq_of_lt (by omega)
  have h2 : (x + 2 * d) % 23 = x + 2 * d := Nat.mod_eq_of_lt (by omega)
  have h3 : (x + 3 * d) % 23 = x + 3 * d := Nat.mod_eq_of_lt (by omega)
  have h4 : (x + 4 * d) % 23 = x + 4 * d := Nat.mod_eq_of_lt (by omega)
  have hmod := z23QuadWitness_no_nontriv_5ap_mod x d hx hd_pos hd_lt
  rw [h1, h2, h3, h4] at hmod
  exact hmod

/-- Exact negation symmetry `-A = A` of `z23QuadWitness` in `Z/23Z`. -/
theorem z23QuadWitness_neg_symm :
    ∀ x : Fin 23, z23QuadWitness ((23 - x.val) % 23) = z23QuadWitness x.val := by
  decide

/-- Stronger universal refutation on `Z/23Z`: even restricting to subsets of density
    strictly exceeding `2/5` (`5 * |A| > 2 * 23`), no positive step count `c > 0`
    is guaranteed for `k = 5` arithmetic progressions in `Z/23Z`. -/
theorem op20_refute_k5_any_pos_popular_diff_z23 (c : Nat) (hc : 0 < c) :
    ¬ (∀ A : Nat → Bool, 2 * 23 < 5 * cardZ 23 A →
        ∃ d, 0 < d ∧ d < 23 ∧ c <= count5APStepZ 23 A d) := by
  have hcard : cardZ 23 z23QuadWitness = 10 := by decide
  have hzero : ∀ d : Fin 23, 0 < d.val → count5APStepZ 23 z23QuadWitness d.val = 0 := by decide
  intro hall
  match hall z23QuadWitness (by omega) with
  | ⟨d, hd_pos, hd_lt, hge⟩ =>
    have hz : count5APStepZ 23 z23QuadWitness d = 0 := hzero ⟨d, hd_lt⟩ hd_pos
    omega

/-! ### Part 5: End-to-End Instantiation of `ArenaFalsifier` & Certified Refutation Pipeline -/

/-- Certified `ArenaFalsifier` for Trap 1 upper 4-AP uniformity on `F_5^2`. -/
def trap1UpperFalsifier :
    ArenaFalsifier (Nat → Bool) (fun A => 625 * f5_2Count4AP A <= (f5_2Card A) ^ 4) where
  checkRefutes A := decide ((f5_2Card A) ^ 4 < 625 * f5_2Count4AP A)
  hsound A h := by
    have hlt : (f5_2Card A) ^ 4 < 625 * f5_2Count4AP A := of_decide_eq_true h
    omega

/-- Certified `ArenaFalsifier` for nontrivial (`d ≠ 0`) Trap 1 upper 4-AP uniformity on `F_5^2`. -/
def trap1NontrivUpperFalsifier :
    ArenaFalsifier (Nat → Bool) (fun A => 625 * f5_2CountNontriv4AP A <= (f5_2Card A) ^ 4) where
  checkRefutes A := decide ((f5_2Card A) ^ 4 < 625 * f5_2CountNontriv4AP A)
  hsound A h := by
    have hlt : (f5_2Card A) ^ 4 < 625 * f5_2CountNontriv4AP A := of_decide_eq_true h
    omega

/-- Certified `ArenaFalsifier` for Trap 1 lower 4-AP uniformity on `F_5^2`. -/
def trap1LowerFalsifier :
    ArenaFalsifier (Nat → Bool) (fun A => (f5_2Card A) ^ 4 <= 625 * f5_2Count4AP A) where
  checkRefutes A := decide (625 * f5_2Count4AP A < (f5_2Card A) ^ 4)
  hsound A h := by
    have hlt : 625 * f5_2Count4AP A < (f5_2Card A) ^ 4 := of_decide_eq_true h
    omega

/-- Certified `ArenaFalsifier` for naive Rényi-2 strong subadditivity on `{0, 1}^3`. -/
def renyi2SubmodFalsifier :
    ArenaFalsifier (Nat → Nat)
      (fun w => renyi2E_XZ w * renyi2E_YZ w <= renyi2E_XYZ w * renyi2E_Z w) where
  checkRefutes w := decide (renyi2E_XYZ w * renyi2E_Z w < renyi2E_XZ w * renyi2E_YZ w)
  hsound w h := by
    have hlt : renyi2E_XYZ w * renyi2E_Z w < renyi2E_XZ w * renyi2E_YZ w := of_decide_eq_true h
    omega

/-- Decidable check that `A ⊆ Z/23Z` is nonempty yet fails the `k = 5` popular-difference
    threshold for every nonzero step `d ∈ {1..22}`. -/
def checkK5PopularDiffZ23Refutes (A : Nat → Bool) : Bool :=
  decide (0 < cardZ 23 A ∧
    ∀ d : Fin 23, 0 < d.val → count5APStepZ 23 A d.val * 23 ^ 4 < (cardZ 23 A) ^ 5)

/-- Certified `ArenaFalsifier` for universal `k = 5` popular common differences on `Z/23Z`. -/
def k5PopularDiffZ23Falsifier :
    ArenaFalsifier (Nat → Bool)
      (fun A => 0 < cardZ 23 A →
        ∃ d, 0 < d ∧ d < 23 ∧ (cardZ 23 A) ^ 5 <= count5APStepZ 23 A d * 23 ^ 4) where
  checkRefutes := checkK5PopularDiffZ23Refutes
  hsound A h := by
    have hdec : 0 < cardZ 23 A ∧
        ∀ d : Fin 23, 0 < d.val → count5APStepZ 23 A d.val * 23 ^ 4 < (cardZ 23 A) ^ 5 :=
      of_decide_eq_true h
    intro hprop
    match hprop hdec.1 with
    | ⟨d, hd_pos, hd_lt, hge⟩ =>
      have hlt : count5APStepZ 23 A d * 23 ^ 4 < (cardZ 23 A) ^ 5 := hdec.2 ⟨d, hd_lt⟩ hd_pos
      omega

/-- End-to-end certified pipeline refutation for Trap 1 upper 4-AP uniformity via `f5SqQuadric`. -/
theorem certified_pipeline_refutes_trap1_upper :
    trap1UpperFalsifier.checkRefutes f5SqQuadric = true ∧
    ∃ h, runArenaFalsifier trap1UpperFalsifier f5SqQuadric = PipelineVerdict.refuted h := by
  have hflag : trap1UpperFalsifier.checkRefutes f5SqQuadric = true := by decide
  exact ⟨hflag, _, runArenaFalsifier_eq_refuted trap1UpperFalsifier f5SqQuadric hflag⟩

/-- End-to-end certified pipeline refutation for nontrivial (`d ≠ 0`) Trap 1 upper uniformity. -/
theorem certified_pipeline_refutes_trap1_nontriv_upper :
    trap1NontrivUpperFalsifier.checkRefutes f5SqQuadric = true ∧
    ∃ h, runArenaFalsifier trap1NontrivUpperFalsifier f5SqQuadric = PipelineVerdict.refuted h := by
  have hflag : trap1NontrivUpperFalsifier.checkRefutes f5SqQuadric = true := by decide
  exact ⟨hflag, _, runArenaFalsifier_eq_refuted trap1NontrivUpperFalsifier f5SqQuadric hflag⟩

/-- End-to-end certified pipeline refutation for Trap 1 lower 4-AP uniformity via `f5SqQuadricComp`. -/
theorem certified_pipeline_refutes_trap1_lower :
    trap1LowerFalsifier.checkRefutes f5SqQuadricComp = true ∧
    ∃ h, runArenaFalsifier trap1LowerFalsifier f5SqQuadricComp = PipelineVerdict.refuted h := by
  have hflag : trap1LowerFalsifier.checkRefutes f5SqQuadricComp = true := by decide
  exact ⟨hflag, _, runArenaFalsifier_eq_refuted trap1LowerFalsifier f5SqQuadricComp hflag⟩

/-- End-to-end certified pipeline refutation for Rényi-2 submodularity via `renyi2CounterW`
    and via a list search containing `renyi2UniformCounterW`. -/
theorem certified_pipeline_refutes_renyi2_submod :
    renyi2SubmodFalsifier.checkRefutes renyi2CounterW = true ∧
    renyi2SubmodFalsifier.checkRefutes renyi2UniformCounterW = true ∧
    ∃ h, runArenaSearch renyi2SubmodFalsifier [renyi2CounterW, renyi2UniformCounterW] =
      PipelineVerdict.refuted h := by
  have h1 : renyi2SubmodFalsifier.checkRefutes renyi2CounterW = true := by decide
  have h2 : renyi2SubmodFalsifier.checkRefutes renyi2UniformCounterW = true := by decide
  refine ⟨h1, h2, ?_⟩
  exact runArenaSearch_complete renyi2SubmodFalsifier [renyi2CounterW, renyi2UniformCounterW]
    ⟨renyi2CounterW, List.Mem.head _, h1⟩

/-- End-to-end certified pipeline refutation for `k = 5` popular common differences on `Z/23Z`. -/
theorem certified_pipeline_refutes_k5_popular_diff_z23 :
    k5PopularDiffZ23Falsifier.checkRefutes z23QuadWitness = true ∧
    ∃ h, runArenaFalsifier k5PopularDiffZ23Falsifier z23QuadWitness = PipelineVerdict.refuted h := by
  have hflag : k5PopularDiffZ23Falsifier.checkRefutes z23QuadWitness = true := by decide
  exact ⟨hflag, _, runArenaFalsifier_eq_refuted k5PopularDiffZ23Falsifier z23QuadWitness hflag⟩

end Erdos142.OP20MetaFalsifier
