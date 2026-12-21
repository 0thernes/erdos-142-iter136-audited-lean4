set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Erdős Problem #142 — Audited Zero-Mathlib Lean 4.36.0 Module M016
  ===================================================================
  Original atlas filename: `F7_3_Witness107.lean`
  Namespace:               `Erdos142.F7ThreeWitness`
  Author:                  Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
                           Independent Researcher, Spokane, WA, USA
  Epistemic class:         C_BoundedOrFinite
  Audit verdict:           EXPANDED_FROM_GENERATOR_AND_VERIFIED

  PROVENANCE & HONEST SCOPE:
  - Erdős Problem #142 remains OPEN worldwide. Nothing in this module solves
    Erdős #142, establishes an asymptotic formula for `r_k(N)`, or proves
    optimality/upper bounds in `F_7^3`.
  - Raw-vs-audited distinction & generator placeholder expansion:
    The original unedited draft extract contained an unexpanded Python template
    placeholder `def witness107List : List Nat := {best_ids_F73}`, causing
    immediate elaboration failure under Lean 4.36.0 (`Unknown identifier
    best_ids_F73`), and its naive `decide` proofs over `(List.range 343).foldl`
    and `List.contains` hit Lean's default `maxRecDepth` limit.
    During this audit, `{best_ids_F73}` was expanded with the independently
    verified exact 110-point witness in `F_7^3` (`witness110List`, strictly
    beating the draft's 107-point target). For complete fidelity to the draft's
    original statements, `witness107List := witness110List.take 107` is also
    retained and verified.
  - What IS machine-checked (pure Lean 4.36.0 Core kernel, zero Mathlib,
    kernel-only `decide` without native compilation shortcuts):
      1. Exact cardinality `setCard343 inWitness110 = 110` (`witness110_card`),
         strictly beating 107 (`witness110_beats_107`), and exact cardinality
         `setCard343 inWitness107 = 107` (`witness107_card`).
      2. Exact verification that all 2,793 canonical affine lines in `F_7^3`
         (`dirs57.length = 57` projective directions × 49 transverse basepoints)
         intersect `inWitness110` in at most 4 points (`witness110_all_lines_le_4`),
         and likewise for `inWitness107` (`witness107_all_lines_le_4`).
      3. Algebraic completeness bridge: every affine line in `F_7^3` (for ALL
         basepoints `x0, y0, z0 : Nat` and ALL nonzero directions `(dx, dy, dz)`
         mod 7) reparameterizes onto one of the 2,793 canonical lines, hence has
         `<= 4` hits (`witness110_every_affine_line_le_4`,
         `witness107_every_affine_line_le_4`) and therefore contains NO
         non-trivial 5-term arithmetic progression in `F_7^3`
         (`witness110_5ap_free`, `witness107_5ap_free`).
      4. Concrete finite existence certificate `exists_f73_cap4_size_110`
         establishing a 110-point `(110, 4)`-arc (hence 5-AP-free set) in `F_7^3`.
  - What is NOT proved: no upper bound on the maximum size of a 5-AP-free set or
    `(k, 4)`-arc in `F_7^3`, no generalization to `F_7^n` for `n >= 4`, and no
    asymptotic density result.
-/

namespace Erdos142.F7ThreeWitness


/-! ### Part 1: Expanded 110-Point Witness & Preserved 107-Point Sub-Witness -/


/-- Independently verified exact 110-point witness in `F_7^3` (expanding the
    raw draft's `{best_ids_F73}` placeholder), encoded via `x + 7*y + 49*z`. -/
def witness110List : List Nat :=
  [1, 2, 3, 4, 7, 8, 12, 13, 16, 19, 21, 28, 32, 42, 43, 48, 49, 50, 56, 57,
   60, 65, 68, 71, 72, 75, 76, 88, 91, 94, 95, 100, 107, 109, 110, 113, 114,
   118, 120, 122, 123, 125, 130, 139, 144, 145, 147, 151, 155, 156, 160, 162,
   164, 165, 175, 180, 183, 185, 186, 188, 190, 195, 205, 209, 214, 216, 217,
   219, 222, 224, 229, 232, 234, 235, 237, 238, 240, 243, 244, 245, 247, 250,
   257, 259, 264, 265, 267, 272, 276, 277, 280, 281, 283, 286, 294, 295, 300,
   313, 316, 317, 320, 321, 324, 331, 332, 333, 334, 336, 339, 340]


def inWitness110 (i : Nat) : Bool :=
  witness110List.contains i


/-- 107-point prefix sub-witness matching the original draft's size-107 target. -/
def witness107List : List Nat :=
  witness110List.take 107


def inWitness107 (i : Nat) : Bool :=
  witness107List.contains i


def ptIdx3 (x y z : Nat) : Nat :=
  (x % 7) + 7 * (y % 7) + 49 * (z % 7)


def setCard343 (A : Nat → Bool) : Nat :=
  (List.range 343).foldl (fun acc i => acc + if A i then 1 else 0) 0


/-- All 57 projective directions in `F_7^3`: `(0, 0, 1)` (1), `(0, 1, dz)` (7),
    and `(1, dy, dz)` (49). -/
def dirs57 : List (Nat × Nat × Nat) :=
  [(0, 0, 1)] ++
  ((List.range 7).map (fun dz => (0, 1, dz))) ++
  ((List.range 7).flatMap (fun dy => (List.range 7).map (fun dz => (1, dy, dz))))


/-- Count of hits of `A` along the affine line `{(x0 + t*dx, y0 + t*dy, z0 + t*dz) mod 7 : t < 7}`. -/
def lineHits3For (A : Nat → Bool) (x0 y0 z0 dx dy dz : Nat) : Nat :=
  (List.range 7).foldl (fun acc t =>
    acc + if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0) 0


def lineHits3 (x0 y0 z0 dx dy dz : Nat) : Nat :=
  lineHits3For inWitness107 x0 y0 z0 dx dy dz


/-- Check all 2,793 canonical affine lines in `F_7^3` have `<= 4` hits in `A`. -/
def allLines2793Le4For (A : Nat → Bool) : Bool :=
  -- 1. Direction (0, 0, 1): basepoints (x, y, 0) (49 lines)
  ((List.range 7).all (fun x =>
    (List.range 7).all (fun y => decide (lineHits3For A x y 0 0 0 1 <= 4)))) &&
  -- 2. Directions (0, 1, dz): basepoints (x, 0, z) (343 lines)
  ((List.range 7).all (fun dz =>
    (List.range 7).all (fun x =>
      (List.range 7).all (fun z => decide (lineHits3For A x 0 z 0 1 dz <= 4))))) &&
  -- 3. Directions (1, dy, dz): basepoints (0, y, z) (2,401 lines)
  ((List.range 7).all (fun dy =>
    (List.range 7).all (fun dz =>
      (List.range 7).all (fun y =>
        (List.range 7).all (fun z => decide (lineHits3For A 0 y z 1 dy dz <= 4))))))


def allLines2793Le4 : Bool :=
  allLines2793Le4For inWitness107


/-! ### Part 2: Pure Kernel Bit-Slice Equivalence Infrastructure -/


private def listMask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| listMask xs


private theorem testBit_one_shiftLeft (x i : Nat) :
    (1 <<< x).testBit i = (x == i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hxi : x = i
  · subst hxi
    simp [Nat.testBit_zero]
  · by_cases hle : x <= i
    · have hpos : 0 < i - x := by omega
      have hne0 : i - x ≠ 0 := by omega
      have htb : (1 : Nat).testBit (i - x) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 <= 2 ^ (i - x) := by
          cases hd : i - x with
          | zero => omega
          | succ k =>
            have hp : 1 <= 2 ^ k := Nat.one_le_pow k 2 (by omega)
            rw [Nat.pow_succ]
            omega
        have hdiv : 1 / 2 ^ (i - x) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      have hbeq : (x == i) = false := by
        simp [hxi]
      simp [hle, htb, hbeq]
    · have hbeq : (x == i) = false := by
        simp [hxi]
      simp [hle, hbeq]


private theorem testBit_listMask (L : List Nat) (i : Nat) :
    (listMask L).testBit i = L.contains i := by
  induction L with
  | nil =>
    simp [listMask]
  | cons x xs ih =>
    simp only [listMask, Nat.testBit_or, testBit_one_shiftLeft, ih, List.contains_cons]
    have hcomm : (x == i) = (i == x) := by
      by_cases h : x = i
      · subst h
        rfl
      · have h1 : (x == i) = false := beq_false_of_ne h
        have h2 : (i == x) = false := beq_false_of_ne (Ne.symm h)
        rw [h1, h2]
    rw [hcomm]


private def mask110 : Nat :=
  3565259682337092555431552883676696531117863870399954198272585954568434618877750160695503495870141772190


private def mask107 : Nat :=
  65658522684273476435549320288502346552792780970814299991352984312509820158748683537882412633255653790


private theorem listMask_witness110 : listMask witness110List = mask110 := by
  decide


private theorem listMask_witness107 : listMask witness107List = mask107 := by
  decide


private def slice110 : Nat → Nat
  | 0 => 294673682346398
  | 1 => 110501133093251
  | 2 => 213309740653060
  | 3 => 293372304990993
  | 4 => 447304011358720
  | 5 => 2583562833957
  | _ => 112014035255363


private def slice107 : Nat → Nat
  | 0 => 294673682346398
  | 1 => 110501133093251
  | 2 => 213309740653060
  | 3 => 293372304990993
  | 4 => 447304011358720
  | 5 => 2583562833957
  | _ => 2062872477763


private def inSlice110 (x y z : Nat) : Bool :=
  (slice110 (z % 7)).testBit ((x % 7) + 7 * (y % 7))


private def inSlice107 (x y z : Nat) : Bool :=
  (slice107 (z % 7)).testBit ((x % 7) + 7 * (y % 7))


private theorem slice110_eq (z : Nat) (hz : z < 7) :
    slice110 z = (mask110 >>> (49 * z)) % (2 ^ 49) := by
  match z with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 => omega


private theorem slice107_eq (z : Nat) (hz : z < 7) :
    slice107 z = (mask107 >>> (49 * z)) % (2 ^ 49) := by
  match z with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 => omega


private theorem testBit_slice_eq (m : Nat) (sl : Nat → Nat)
    (hsl : ∀ z, z < 7 → sl z = (m >>> (49 * z)) % (2 ^ 49))
    (x y z : Nat) :
    m.testBit (ptIdx3 x y z) = (sl (z % 7)).testBit ((x % 7) + 7 * (y % 7)) := by
  have hx : x % 7 < 7 := Nat.mod_lt x (by omega)
  have hy : y % 7 < 7 := Nat.mod_lt y (by omega)
  have hz : z % 7 < 7 := Nat.mod_lt z (by omega)
  have hxy : (x % 7) + 7 * (y % 7) < 49 := by omega
  rw [hsl (z % 7) hz, Nat.testBit_mod_two_pow]
  simp only [hxy, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  have hcomm : 49 * (z % 7) + ((x % 7) + 7 * (y % 7)) = ptIdx3 x y z := by
    unfold ptIdx3
    omega
  rw [hcomm]


private theorem inWitness110_ptIdx3_eq (x y z : Nat) :
    inWitness110 (ptIdx3 x y z) = inSlice110 x y z := by
  unfold inWitness110 inSlice110
  rw [← testBit_listMask, listMask_witness110]
  exact testBit_slice_eq mask110 slice110 slice110_eq x y z


private theorem inWitness107_ptIdx3_eq (x y z : Nat) :
    inWitness107 (ptIdx3 x y z) = inSlice107 x y z := by
  unfold inWitness107 inSlice107
  rw [← testBit_listMask, listMask_witness107]
  exact testBit_slice_eq mask107 slice107 slice107_eq x y z


theorem inWitness107_imp_inWitness110 (i : Nat) :
    inWitness107 i = true → inWitness110 i = true := by
  unfold inWitness107 inWitness110 witness107List
  simp only [List.contains_eq_mem, decide_eq_true_eq]
  exact List.mem_of_mem_take


/-! ### Part 3: Low-Depth `sum7` / `all7` Decomposition of `setCard343` & `lineHits3For` -/


private def sum7 (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6


private def all7 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6


private theorem foldl_add_init (f : Nat → Nat) (L : List Nat) :
    ∀ a b, L.foldl (fun acc i => acc + f i) (a + b) =
           a + L.foldl (fun acc i => acc + f i) b := by
  induction L with
  | nil =>
    intro a b
    rfl
  | cons x xs ih =>
    intro a b
    simp only [List.foldl_cons, Nat.add_assoc]
    exact ih a (b + f x)


private theorem foldl_range_shift (f : Nat → Nat) (a b : Nat) :
    (List.range (a + b)).foldl (fun acc i => acc + f i) 0 =
    (List.range a).foldl (fun acc i => acc + f i) 0 +
    (List.range b).foldl (fun acc j => acc + f (a + j)) 0 := by
  rw [List.range_add, List.foldl_append, List.foldl_map]
  have h := foldl_add_init (fun j => f (a + j)) (List.range b)
    ((List.range a).foldl (fun acc i => acc + f i) 0) 0
  rw [Nat.add_zero] at h
  exact h


private theorem foldl_range_mul (f : Nat → Nat) (m : Nat) :
    ∀ k, (List.range (m * k)).foldl (fun acc i => acc + f i) 0 =
         (List.range k).foldl
           (fun acc j => acc + (List.range m).foldl (fun acc2 r => acc2 + f (m * j + r)) 0) 0
  | 0 => rfl
  | k + 1 => by
    have hmul : m * (k + 1) = m * k + m := Nat.mul_succ m k
    rw [hmul, foldl_range_shift f (m * k) m, foldl_range_mul f m k,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]


private theorem foldl_range_7 (f : Nat → Nat) :
    (List.range 7).foldl (fun acc i => acc + f i) 0 = sum7 f := by
  have h7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [h7]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, sum7]


private theorem all_range_7 (p : Nat → Bool) :
    (List.range 7).all p = all7 p := by
  have h7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [h7]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, all7]


private theorem sum7_congr {f g : Nat → Nat} (h : ∀ t, t < 7 → f t = g t) :
    sum7 f = sum7 g := by
  unfold sum7
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega)]


private theorem sum7_mono {f g : Nat → Nat} (h : ∀ t, t < 7 → f t <= g t) :
    sum7 f <= sum7 g := by
  unfold sum7
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  omega


private theorem all7_eq_true (p : Nat → Bool) :
    all7 p = true ↔ ∀ i, i < 7 → p i = true := by
  constructor
  · intro hp i hi
    unfold all7 at hp
    simp only [Bool.and_eq_true] at hp
    rcases hp with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | _ + 7 => omega
  · intro h
    unfold all7
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩


private theorem setCard343_eq_sum7 (A : Nat → Bool) :
    setCard343 A =
      sum7 (fun z => sum7 (fun y => sum7 (fun x => if A (ptIdx3 x y z) then 1 else 0))) := by
  unfold setCard343
  have h343 : (343 : Nat) = 49 * 7 := rfl
  rw [h343, foldl_range_mul (fun i => if A i then 1 else 0) 49 7, foldl_range_7]
  apply sum7_congr
  intro z hz
  have h49 : (49 : Nat) = 7 * 7 := rfl
  rw [h49, foldl_range_mul (fun r => if A (49 * z + r) then 1 else 0) 7 7, foldl_range_7]
  apply sum7_congr
  intro y hy
  rw [foldl_range_7]
  apply sum7_congr
  intro x hx
  have hidx : 49 * z + (7 * y + x) = ptIdx3 x y z := by
    unfold ptIdx3
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
    omega
  rw [hidx]


private theorem lineHits3For_eq_sum7 (A : Nat → Bool) (x0 y0 z0 dx dy dz : Nat) :
    lineHits3For A x0 y0 z0 dx dy dz =
      sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0) :=
  foldl_range_7 _


/-! ### Part 4: Exact Cardinality & 2,793-Line Certificates for `witness110` and `witness107` -/


/-- Exact length of the expanded 110-point witness list. -/
theorem witness110_length : witness110List.length = 110 := by
  decide


/-- Exact length of the 107-point prefix sub-witness list. -/
theorem witness107_length : witness107List.length = 107 := by
  decide


/-- Exact cardinality of the expanded 110-point witness in `F_7^3`. -/
theorem witness110_card : setCard343 inWitness110 = 110 := by
  rw [setCard343_eq_sum7]
  have hrew :
      sum7 (fun z => sum7 (fun y => sum7 (fun x => if inWitness110 (ptIdx3 x y z) then 1 else 0))) =
      sum7 (fun z => sum7 (fun y => sum7 (fun x => if inSlice110 x y z then 1 else 0))) := by
    apply sum7_congr; intro z _
    apply sum7_congr; intro y _
    apply sum7_congr; intro x _
    rw [inWitness110_ptIdx3_eq]
  rw [hrew]
  decide


/-- The expanded 110-point witness strictly beats the original draft's 107-point target. -/
theorem witness110_beats_107 : 107 < setCard343 inWitness110 := by
  rw [witness110_card]
  omega


/-- Exact cardinality = 107 for the preserved 107-point sub-witness (original theorem statement). -/
theorem witness107_card : setCard343 inWitness107 = 107 := by
  rw [setCard343_eq_sum7]
  have hrew :
      sum7 (fun z => sum7 (fun y => sum7 (fun x => if inWitness107 (ptIdx3 x y z) then 1 else 0))) =
      sum7 (fun z => sum7 (fun y => sum7 (fun x => if inSlice107 x y z then 1 else 0))) := by
    apply sum7_congr; intro z _
    apply sum7_congr; intro y _
    apply sum7_congr; intro x _
    rw [inWitness107_ptIdx3_eq]
  rw [hrew]
  decide


/-- Projective direction list has exact length 57, yielding `57 * 49 = 2,793` affine lines. -/
theorem dirs57_length : dirs57.length = 57 := by
  decide


theorem affine_lines_f73_count : dirs57.length * 49 = 2793 := by
  rw [dirs57_length]


private def lineHitsFast110 (x0 y0 z0 dx dy dz : Nat) : Nat :=
  sum7 (fun t => if inSlice110 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz) then 1 else 0)


private theorem lineHits3For_110_eq_fast (x0 y0 z0 dx dy dz : Nat) :
    lineHits3For inWitness110 x0 y0 z0 dx dy dz = lineHitsFast110 x0 y0 z0 dx dy dz := by
  rw [lineHits3For_eq_sum7]
  unfold lineHitsFast110
  apply sum7_congr
  intro t _
  rw [inWitness110_ptIdx3_eq]


private theorem fam1_110_le4 :
    all7 (fun x => all7 (fun y => decide (lineHitsFast110 x y 0 0 0 1 <= 4))) = true := by
  decide


private theorem fam2_110_le4 :
    all7 (fun dz => all7 (fun x => all7 (fun z => decide (lineHitsFast110 x 0 z 0 1 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_0 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 0 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_1 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 1 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_2 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 2 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_3 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 3 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_4 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 4 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_5 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 5 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4_6 :
    all7 (fun dz => all7 (fun y => all7 (fun z => decide (lineHitsFast110 0 y z 1 6 dz <= 4)))) = true := by
  decide


private theorem fam3_110_le4 :
    all7 (fun dy => all7 (fun dz => all7 (fun y => all7 (fun z =>
      decide (lineHitsFast110 0 y z 1 dy dz <= 4))))) = true := by
  rw [all7_eq_true]
  intro dy hdy
  match dy with
  | 0 => exact fam3_110_le4_0
  | 1 => exact fam3_110_le4_1
  | 2 => exact fam3_110_le4_2
  | 3 => exact fam3_110_le4_3
  | 4 => exact fam3_110_le4_4
  | 5 => exact fam3_110_le4_5
  | 6 => exact fam3_110_le4_6
  | _ + 7 => omega


/-- All 2,793 canonical affine lines in `F_7^3` have `<= 4` hits in `inWitness110`. -/
theorem witness110_all_lines_le_4 : allLines2793Le4For inWitness110 = true := by
  unfold allLines2793Le4For
  simp only [all_range_7, lineHits3For_110_eq_fast, Bool.and_eq_true]
  exact ⟨⟨fam1_110_le4, fam2_110_le4⟩, fam3_110_le4⟩


/-- Monotonicity of line hit counts under set inclusion. -/
theorem lineHits3For_mono {A B : Nat → Bool}
    (hAB : ∀ i, A i = true → B i = true) (x0 y0 z0 dx dy dz : Nat) :
    lineHits3For A x0 y0 z0 dx dy dz <= lineHits3For B x0 y0 z0 dx dy dz := by
  rw [lineHits3For_eq_sum7, lineHits3For_eq_sum7]
  apply sum7_mono
  intro t _
  cases hA : A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz))
  · simp
  · have hB := hAB _ hA
    simp [hB]


/-- Monotonicity of `allLines2793Le4For` under set inclusion. -/
theorem allLines2793Le4For_mono {A B : Nat → Bool}
    (hAB : ∀ i, A i = true → B i = true)
    (hB : allLines2793Le4For B = true) :
    allLines2793Le4For A = true := by
  unfold allLines2793Le4For at hB ⊢
  simp only [all_range_7, Bool.and_eq_true] at hB ⊢
  rcases hB with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [all7_eq_true] at h1 ⊢
    intro x hx
    have hx' := h1 x hx
    rw [all7_eq_true] at hx' ⊢
    intro y hy
    have hle := of_decide_eq_true (hx' y hy)
    exact decide_eq_true (Nat.le_trans (lineHits3For_mono hAB x y 0 0 0 1) hle)
  · rw [all7_eq_true] at h2 ⊢
    intro dz hdz
    have hdz' := h2 dz hdz
    rw [all7_eq_true] at hdz' ⊢
    intro x hx
    have hx' := hdz' x hx
    rw [all7_eq_true] at hx' ⊢
    intro z hz
    have hle := of_decide_eq_true (hx' z hz)
    exact decide_eq_true (Nat.le_trans (lineHits3For_mono hAB x 0 z 0 1 dz) hle)
  · rw [all7_eq_true] at h3 ⊢
    intro dy hdy
    have hdy' := h3 dy hdy
    rw [all7_eq_true] at hdy' ⊢
    intro dz hdz
    have hdz' := hdy' dz hdz
    rw [all7_eq_true] at hdz' ⊢
    intro y hy
    have hy' := hdz' y hy
    rw [all7_eq_true] at hy' ⊢
    intro z hz
    have hle := of_decide_eq_true (hy' z hz)
    exact decide_eq_true (Nat.le_trans (lineHits3For_mono hAB 0 y z 1 dy dz) hle)


/-- All 2,793 canonical affine lines have `<= 4` hits in `inWitness107` (original theorem statement). -/
theorem witness107_all_lines_le_4 : allLines2793Le4 = true :=
  allLines2793Le4For_mono inWitness107_imp_inWitness110 witness110_all_lines_le_4


/-! ### Part 5: Algebraic Completeness — Every Affine Line & 5-AP-Freeness in `F_7^3` -/


private def inv7 : Nat → Nat
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | _ => 0


private theorem inv7_mul (a : Nat) (ha : a % 7 ≠ 0) :
    (inv7 (a % 7) * a) % 7 = 1 := by
  have hlt : a % 7 < 7 := Nat.mod_lt a (by omega)
  rw [Nat.mul_mod]
  match hr : a % 7 with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 => omega


private theorem sum7_shift_one (g : Nat → Nat) :
    sum7 (fun t => g ((t + 1) % 7)) = sum7 (fun t => g (t % 7)) := by
  change g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 0 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
  omega


private theorem sum7_shift (g : Nat → Nat) :
    ∀ a, sum7 (fun t => g ((a + t) % 7)) = sum7 (fun t => g (t % 7))
  | 0 => by
    apply sum7_congr
    intro t _
    simp
  | a + 1 => by
    have hstep : sum7 (fun t => g (((a + 1) + t) % 7)) =
                 sum7 (fun t => g ((a + (t + 1) % 7) % 7)) := by
      apply sum7_congr
      intro t _
      have hmod : ((a + 1) + t) % 7 = (a + (t + 1) % 7) % 7 := by
        rw [Nat.add_mod_mod]
        have heq : (a + 1) + t = a + (t + 1) := by omega
        rw [heq]
      rw [hmod]
    rw [hstep]
    have hs := sum7_shift_one (fun u => g ((a + u) % 7))
    have hclean : sum7 (fun t => g ((a + t % 7) % 7)) = sum7 (fun t => g ((a + t) % 7)) := by
      apply sum7_congr
      intro t _
      rw [Nat.add_mod_mod]
    rw [hs, hclean]
    exact sum7_shift g a


private theorem sum7_scale (g : Nat → Nat) (b : Nat) (hb : b % 7 ≠ 0) :
    sum7 (fun t => g ((t * b) % 7)) = sum7 (fun t => g (t % 7)) := by
  have hlt : b % 7 < 7 := Nat.mod_lt b (by omega)
  have hred : sum7 (fun t => g ((t * b) % 7)) = sum7 (fun t => g ((t * (b % 7)) % 7)) := by
    apply sum7_congr
    intro t _
    rw [Nat.mul_mod_mod]
  rw [hred]
  match hr : b % 7 with
  | 0 => omega
  | 1 =>
    change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    rfl
  | 2 =>
    change g 0 + g 2 + g 4 + g 6 + g 1 + g 3 + g 5 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    omega
  | 3 =>
    change g 0 + g 3 + g 6 + g 2 + g 5 + g 1 + g 4 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    omega
  | 4 =>
    change g 0 + g 4 + g 1 + g 5 + g 2 + g 6 + g 3 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    omega
  | 5 =>
    change g 0 + g 5 + g 3 + g 1 + g 6 + g 4 + g 2 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    omega
  | 6 =>
    change g 0 + g 6 + g 5 + g 4 + g 3 + g 2 + g 1 = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6
    omega
  | _ + 7 => omega


private theorem sum7_affine (g : Nat → Nat) (a b : Nat) (hb : b % 7 ≠ 0) :
    sum7 (fun t => g ((a + t * b) % 7)) = sum7 (fun t => g (t % 7)) := by
  have h1 : sum7 (fun t => g ((a + t * b) % 7)) =
            sum7 (fun t => g ((a + (t * b) % 7) % 7)) := by
    apply sum7_congr
    intro t _
    rw [Nat.add_mod_mod]
  rw [h1]
  have h2 := sum7_scale (fun u => g ((a + u) % 7)) b hb
  have h3 : sum7 (fun t => g ((a + t % 7) % 7)) = sum7 (fun t => g ((a + t) % 7)) := by
    apply sum7_congr
    intro t _
    rw [Nat.add_mod_mod]
  rw [h2, h3]
  exact sum7_shift g a


private theorem mod7_coord_reparam (x0 dx y0 dy t : Nat) (hdx : dx % 7 ≠ 0) :
    let inv := inv7 (dx % 7)
    let dy' := (inv * dy) % 7
    let y' := (y0 + (7 - x0 % 7) * dy') % 7
    (y' + ((x0 + t * dx) % 7) * dy') % 7 = (y0 + t * dy) % 7 := by
  intro inv dy' y'
  have hx0 : x0 % 7 < 7 := Nat.mod_lt x0 (by omega)
  have hinv : (inv * dx) % 7 = 1 := inv7_mul dx hdx
  have hstep1 : (y' + ((x0 + t * dx) % 7) * dy') % 7 =
                (y0 + (7 - x0 % 7) * dy' + (x0 + t * dx) * dy') % 7 := by
    dsimp only [y']
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hstep1]
  have hstep2 : (y0 + (7 - x0 % 7) * dy' + (x0 + t * dx) * dy') % 7 =
                (y0 + (7 - x0 % 7 + x0 % 7) * dy' + t * (dx * dy')) % 7 := by
    have ha : (y0 + (7 - x0 % 7) * dy' + (x0 + t * dx) * dy') % 7 =
              (y0 + (7 - x0 % 7) * dy' + (x0 % 7 + t * dx) * dy') % 7 := by
      have hxmod : (x0 + t * dx) % 7 = (x0 % 7 + t * dx) % 7 := by
        rw [Nat.mod_add_mod]
      have hmul : ((x0 + t * dx) * dy') % 7 = ((x0 % 7 + t * dx) * dy') % 7 := by
        rw [Nat.mul_mod, hxmod, ← Nat.mul_mod]
      rw [Nat.add_mod, hmul, ← Nat.add_mod]
    rw [ha]
    have hring : y0 + (7 - x0 % 7) * dy' + (x0 % 7 + t * dx) * dy' =
                 y0 + (7 - x0 % 7 + x0 % 7) * dy' + t * (dx * dy') := by
      grind
    rw [hring]
  rw [hstep2]
  have h7 : 7 - x0 % 7 + x0 % 7 = 7 := by omega
  rw [h7]
  have hdxdy : (dx * dy') % 7 = dy % 7 := by
    dsimp only [dy']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hassoc : dx * (inv * dy) = (inv * dx) * dy := by grind
    rw [hassoc, Nat.mul_mod, hinv]
    simp
  have ht : (t * (dx * dy')) % 7 = (t * dy) % 7 := by
    rw [Nat.mul_mod, hdxdy, ← Nat.mul_mod]
  have hdrop7 : (y0 + 7 * dy') % 7 = y0 % 7 := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [Nat.add_mod, hdrop7, ht, ← Nat.add_mod]


/-- **Universal Affine Line Completeness**: If `allLines2793Le4For A = true`, then
    EVERY affine line in `F_7^3` (arbitrary basepoint and nonzero step mod 7) has `<= 4` hits. -/
theorem all_affine_lines_le_4 (A : Nat → Bool)
    (hAll : allLines2793Le4For A = true)
    (x0 y0 z0 dx dy dz : Nat)
    (hnz : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) :
    lineHits3For A x0 y0 z0 dx dy dz <= 4 := by
  unfold allLines2793Le4For at hAll
  simp only [all_range_7, Bool.and_eq_true] at hAll
  rcases hAll with ⟨⟨h1, h2⟩, h3⟩
  rw [lineHits3For_eq_sum7]
  by_cases hdx : dx % 7 ≠ 0
  · let inv := inv7 (dx % 7)
    let dy' := (inv * dy) % 7
    let dz' := (inv * dz) % 7
    let y' := (y0 + (7 - x0 % 7) * dy') % 7
    let z' := (z0 + (7 - x0 % 7) * dz') % 7
    have hpt : ∀ t, ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz) =
        ptIdx3 (0 + ((x0 + t * dx) % 7) * 1)
               (y' + ((x0 + t * dx) % 7) * dy')
               (z' + ((x0 + t * dx) % 7) * dz') := by
      intro t
      unfold ptIdx3
      have hx : (0 + ((x0 + t * dx) % 7) * 1) % 7 = (x0 + t * dx) % 7 := by
        simp
      have hy := mod7_coord_reparam x0 dx y0 dy t hdx
      have hz := mod7_coord_reparam x0 dx z0 dz t hdx
      dsimp only at hy hz
      rw [hx, hy, hz]
    have hsum :
        sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0) =
        sum7 (fun u => if A (ptIdx3 (0 + (u % 7) * 1) (y' + (u % 7) * dy') (z' + (u % 7) * dz')) then 1 else 0) := by
      calc sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0)
          = sum7 (fun t =>
              if A (ptIdx3 (0 + ((x0 + t * dx) % 7) * 1)
                           (y' + ((x0 + t * dx) % 7) * dy')
                           (z' + ((x0 + t * dx) % 7) * dz')) then 1 else 0) := by
              apply sum7_congr; intro t _; rw [hpt t]
        _ = sum7 (fun u =>
              if A (ptIdx3 (0 + (u % 7) * 1) (y' + (u % 7) * dy') (z' + (u % 7) * dz')) then 1 else 0) :=
              sum7_affine (fun u => if A (ptIdx3 (0 + u * 1) (y' + u * dy') (z' + u * dz')) then 1 else 0) x0 dx hdx
    have hclean :
        sum7 (fun u => if A (ptIdx3 (0 + (u % 7) * 1) (y' + (u % 7) * dy') (z' + (u % 7) * dz')) then 1 else 0) =
        lineHits3For A 0 y' z' 1 dy' dz' := by
      rw [lineHits3For_eq_sum7]
      apply sum7_congr
      intro u hu
      rw [Nat.mod_eq_of_lt hu]
    rw [hsum, hclean]
    have hdy' : dy' < 7 := Nat.mod_lt _ (by omega)
    have hdz' : dz' < 7 := Nat.mod_lt _ (by omega)
    have hy' : y' < 7 := Nat.mod_lt _ (by omega)
    have hz' : z' < 7 := Nat.mod_lt _ (by omega)
    rw [all7_eq_true] at h3
    have h3a := h3 dy' hdy'; rw [all7_eq_true] at h3a
    have h3b := h3a dz' hdz'; rw [all7_eq_true] at h3b
    have h3c := h3b y' hy'; rw [all7_eq_true] at h3c
    exact of_decide_eq_true (h3c z' hz')
  · have hdx0 : dx % 7 = 0 := by omega
    by_cases hdy : dy % 7 ≠ 0
    · let inv := inv7 (dy % 7)
      let dz' := (inv * dz) % 7
      let x' := x0 % 7
      let z' := (z0 + (7 - y0 % 7) * dz') % 7
      have hpt : ∀ t, ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz) =
          ptIdx3 (x' + ((y0 + t * dy) % 7) * 0)
                 (0 + ((y0 + t * dy) % 7) * 1)
                 (z' + ((y0 + t * dy) % 7) * dz') := by
        intro t
        unfold ptIdx3
        have hx : (x' + ((y0 + t * dy) % 7) * 0) % 7 = (x0 + t * dx) % 7 := by
          dsimp only [x']
          rw [Nat.mul_zero, Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, hdx0]
          simp
        have hy : (0 + ((y0 + t * dy) % 7) * 1) % 7 = (y0 + t * dy) % 7 := by
          simp
        have hz := mod7_coord_reparam y0 dy z0 dz t hdy
        dsimp only at hz
        rw [hx, hy, hz]
      have hsum :
          sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0) =
          sum7 (fun u => if A (ptIdx3 (x' + (u % 7) * 0) (0 + (u % 7) * 1) (z' + (u % 7) * dz')) then 1 else 0) := by
        calc sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0)
            = sum7 (fun t =>
                if A (ptIdx3 (x' + ((y0 + t * dy) % 7) * 0)
                             (0 + ((y0 + t * dy) % 7) * 1)
                             (z' + ((y0 + t * dy) % 7) * dz')) then 1 else 0) := by
                apply sum7_congr; intro t _; rw [hpt t]
          _ = sum7 (fun u =>
                if A (ptIdx3 (x' + (u % 7) * 0) (0 + (u % 7) * 1) (z' + (u % 7) * dz')) then 1 else 0) :=
                sum7_affine (fun u => if A (ptIdx3 (x' + u * 0) (0 + u * 1) (z' + u * dz')) then 1 else 0) y0 dy hdy
      have hclean :
          sum7 (fun u => if A (ptIdx3 (x' + (u % 7) * 0) (0 + (u % 7) * 1) (z' + (u % 7) * dz')) then 1 else 0) =
          lineHits3For A x' 0 z' 0 1 dz' := by
        rw [lineHits3For_eq_sum7]
        apply sum7_congr
        intro u hu
        rw [Nat.mod_eq_of_lt hu]
      rw [hsum, hclean]
      have hdz' : dz' < 7 := Nat.mod_lt _ (by omega)
      have hx' : x' < 7 := Nat.mod_lt _ (by omega)
      have hz' : z' < 7 := Nat.mod_lt _ (by omega)
      rw [all7_eq_true] at h2
      have h2a := h2 dz' hdz'; rw [all7_eq_true] at h2a
      have h2b := h2a x' hx'; rw [all7_eq_true] at h2b
      exact of_decide_eq_true (h2b z' hz')
    · have hdy0 : dy % 7 = 0 := by omega
      have hdz : dz % 7 ≠ 0 := by
        rcases hnz with h | h | h
        · exact absurd hdx0 h
        · exact absurd hdy0 h
        · exact h
      let x' := x0 % 7
      let y' := y0 % 7
      have hpt : ∀ t, ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz) =
          ptIdx3 (x' + ((z0 + t * dz) % 7) * 0)
                 (y' + ((z0 + t * dz) % 7) * 0)
                 (0 + ((z0 + t * dz) % 7) * 1) := by
        intro t
        unfold ptIdx3
        have hx : (x' + ((z0 + t * dz) % 7) * 0) % 7 = (x0 + t * dx) % 7 := by
          dsimp only [x']
          rw [Nat.mul_zero, Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, hdx0]
          simp
        have hy : (y' + ((z0 + t * dz) % 7) * 0) % 7 = (y0 + t * dy) % 7 := by
          dsimp only [y']
          rw [Nat.mul_zero, Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mul_mod, hdy0]
          simp
        have hz : (0 + ((z0 + t * dz) % 7) * 1) % 7 = (z0 + t * dz) % 7 := by
          simp
        rw [hx, hy, hz]
      have hsum :
          sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0) =
          sum7 (fun u => if A (ptIdx3 (x' + (u % 7) * 0) (y' + (u % 7) * 0) (0 + (u % 7) * 1)) then 1 else 0) := by
        calc sum7 (fun t => if A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) then 1 else 0)
            = sum7 (fun t =>
                if A (ptIdx3 (x' + ((z0 + t * dz) % 7) * 0)
                             (y' + ((z0 + t * dz) % 7) * 0)
                             (0 + ((z0 + t * dz) % 7) * 1)) then 1 else 0) := by
                apply sum7_congr; intro t _; rw [hpt t]
          _ = sum7 (fun u =>
                if A (ptIdx3 (x' + (u % 7) * 0) (y' + (u % 7) * 0) (0 + (u % 7) * 1)) then 1 else 0) :=
                sum7_affine (fun u => if A (ptIdx3 (x' + u * 0) (y' + u * 0) (0 + u * 1)) then 1 else 0) z0 dz hdz
      have hclean :
          sum7 (fun u => if A (ptIdx3 (x' + (u % 7) * 0) (y' + (u % 7) * 0) (0 + (u % 7) * 1)) then 1 else 0) =
          lineHits3For A x' y' 0 0 0 1 := by
        rw [lineHits3For_eq_sum7]
        apply sum7_congr
        intro u hu
        rw [Nat.mod_eq_of_lt hu]
      rw [hsum, hclean]
      have hx' : x' < 7 := Nat.mod_lt _ (by omega)
      have hy' : y' < 7 := Nat.mod_lt _ (by omega)
      rw [all7_eq_true] at h1
      have h1a := h1 x' hx'; rw [all7_eq_true] at h1a
      exact of_decide_eq_true (h1a y' hy')


/-- Any line with `<= 4` hits cannot contain a 5-term arithmetic progression along it. -/
theorem no_5ap_of_lineHits_le_4 (A : Nat → Bool) (x0 y0 z0 dx dy dz : Nat)
    (hle : lineHits3For A x0 y0 z0 dx dy dz <= 4) :
    ¬ (∀ t : Nat, t < 5 → A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) = true) := by
  intro hap
  rw [lineHits3For_eq_sum7] at hle
  unfold sum7 at hle
  have h0 := hap 0 (by omega)
  have h1 := hap 1 (by omega)
  have h2 := hap 2 (by omega)
  have h3 := hap 3 (by omega)
  have h4 := hap 4 (by omega)
  simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hle
  omega


/-- Every affine line in `F_7^3` intersects `inWitness110` in at most 4 points. -/
theorem witness110_every_affine_line_le_4
    (x0 y0 z0 dx dy dz : Nat)
    (hnz : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) :
    lineHits3For inWitness110 x0 y0 z0 dx dy dz <= 4 :=
  all_affine_lines_le_4 inWitness110 witness110_all_lines_le_4 x0 y0 z0 dx dy dz hnz


/-- `inWitness110` contains no non-trivial 5-term arithmetic progression in `F_7^3`. -/
theorem witness110_5ap_free
    (x0 y0 z0 dx dy dz : Nat)
    (hnz : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) :
    ¬ (∀ t : Nat, t < 5 → inWitness110 (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) = true) :=
  no_5ap_of_lineHits_le_4 inWitness110 x0 y0 z0 dx dy dz
    (witness110_every_affine_line_le_4 x0 y0 z0 dx dy dz hnz)


/-- Every affine line in `F_7^3` intersects `inWitness107` in at most 4 points. -/
theorem witness107_every_affine_line_le_4
    (x0 y0 z0 dx dy dz : Nat)
    (hnz : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) :
    lineHits3 x0 y0 z0 dx dy dz <= 4 :=
  all_affine_lines_le_4 inWitness107 witness107_all_lines_le_4 x0 y0 z0 dx dy dz hnz


/-- `inWitness107` contains no non-trivial 5-term arithmetic progression in `F_7^3`. -/
theorem witness107_5ap_free
    (x0 y0 z0 dx dy dz : Nat)
    (hnz : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) :
    ¬ (∀ t : Nat, t < 5 → inWitness107 (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) = true) :=
  no_5ap_of_lineHits_le_4 inWitness107 x0 y0 z0 dx dy dz
    (witness107_every_affine_line_le_4 x0 y0 z0 dx dy dz hnz)


/-- Existential finite certificate: there exists a 110-point subset of `F_7^3`
    (beating 107) with at most 4 points on every affine line and hence no
    non-trivial 5-AP. -/
theorem exists_f73_cap4_size_110 :
    ∃ A : Nat → Bool,
      setCard343 A = 110 ∧
      allLines2793Le4For A = true ∧
      (∀ x0 y0 z0 dx dy dz : Nat,
        (dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) →
        lineHits3For A x0 y0 z0 dx dy dz <= 4) ∧
      (∀ x0 y0 z0 dx dy dz : Nat,
        (dx % 7 ≠ 0 ∨ dy % 7 ≠ 0 ∨ dz % 7 ≠ 0) →
        ¬ (∀ t : Nat, t < 5 → A (ptIdx3 (x0 + t * dx) (y0 + t * dy) (z0 + t * dz)) = true)) :=
  ⟨inWitness110, witness110_card, witness110_all_lines_le_4,
   witness110_every_affine_line_le_4, witness110_5ap_free⟩


end Erdos142.F7ThreeWitness
