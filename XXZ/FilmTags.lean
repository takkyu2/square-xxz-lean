module

public import XXZ.FilmGauge

/-!
# Certified signed symbols and the orientation of virtual bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


def opposite (r : ℕ) (x : Rows) := x.map fun z => 2^52 * Gram.spaced 52 r - z

def checkedSign (r : ℕ) (xs : Slices) : Bool :=
  xs.all fun x => x.length == r &&
    Strip.Test.each r fun i => Strip.Test.each r fun j =>
      decide (val 52 (opposite r x) i j = -val 52 x i j)

def word (r : ℕ) (xs : Slices) (s : Bool × ℕ) : Rows :=
  if s.1 then opposite r (xs[s.2]?.getD []) else xs[s.2]?.getD []

def marked (r : ℕ) (xs : Slices) (s : Bool × ℕ) :=
  (if s.1 then (-1:ℝ) else 1) • ((2:ℝ)^50)⁻¹ • Strip.overReal (atSlice r 52 xs s.2)

theorem read_word (hc : checkedSign r ts = true) {s : Bool × ℕ} (hs : s.2 < ts.length) :
    (word r ts s).length = r ∧ ((2:ℝ)^50)⁻¹ • Strip.overReal (matrix r r 52 (word r ts s)) =
      marked r ts s := by
  obtain ⟨b,j⟩ := s
  change j < ts.length at hs
  have hh := List.all_eq_true.mp hc _ (List.getElem_mem hs)
  simp only [Bool.and_eq_true,beq_iff_eq,Strip.Test.each_iff,decide_eq_true_eq] at hh
  cases b
  · simp [word,marked,atSlice,hs,hh.1]
  · have hn : matrix r r 52 (opposite r ts[j]) = -matrix r r 52 ts[j] :=
      Matrix.ext fun i k => hh.2 i k
    have hm : Strip.overReal (-matrix r r 52 ts[j]) = -Strip.overReal (matrix r r 52 ts[j]) := by
      ext; simp [Strip.overReal]
    constructor
    · simp [word,opposite,hs,hh.1]
    · simp [word,marked,atSlice,hs,hn,hm]

def symbols (r : ℕ) (e : Bool) (xs : Slices) (ι : X ≃ Fin k) (s : X → Bool × ℕ) :=
  List.ofFn fun i => symbol r 52 (word r xs (s (ι.symm i))) e

structure Print (r : ℕ) (e : Bool) (ι : X ≃ Fin k) (T : X → Mat (Fin r)) (ts : Slices) : Prop where
  cap : Capacity T 2
  length : ts.length = k
  width : ∀ t ∈ ts, t.length = r
  eq : T = turn e (symbolMap r k ts) ∘ ι


theorem symbol_width {x : Rows} (hr : r ≤ 32) (hx : x.length = r) (e : Bool) :
    (symbol r 52 x e).length = r := by
  cases e
  · simp only [symbol,Bool.false_eq_true,ite_false]
    exact hx
  simp only [symbol,ite_true]
  exact turnRows_length hx (by omega : r ≤ 2^7) _

theorem turn_general (e : Bool) (A : Slices) (i : Fin k) (S : ℝ) (w : ℕ) (B : Rect r r)
    (h : atSlice r w A i.val = if e then Bᵀ else B) :
    turn e (Strip.column r w k S A) i = S⁻¹ • Strip.overReal B := by
  cases e
  · simp only [turn,Bool.false_eq_true,ite_false,Strip.column,h]
  simp only [turn,ite_true,Strip.column,h,Strip.overReal_tr,conjTranspose_smul,star_trivial,
    conjTranspose_conjTranspose]

theorem turn_column {x : Rows} (hr : r ≤ 32) (hx : x.length = r) (e : Bool)
    (A : Slices) (i : Fin k) (he : A[i.val]?.getD [] = symbol r 52 x e) :
    turn e (symbolMap r k A) i = ((2:ℝ)^50)⁻¹ • Strip.overReal (matrix r r 52 x) := by
  apply turn_general e A i ((2:ℝ)^50) 52 (matrix r r 52 x)
  rw [atSlice,he,symbol_matrix hx (by omega : r ≤ 120)]

omit [Fintype X] [DecidableEq X] in
theorem symbols_at (ι : X ≃ Fin k) (s : X → Bool × ℕ) (x : X) :
    (symbols r e ts ι s)[(ι x).val]?.getD [] = symbol r 52 (word r ts (s x)) e := by
  simp [symbols,(ι x).isLt]

omit [Fintype X] [DecidableEq X] in
theorem symbols_width (hr : r ≤ 32) (hc : checkedSign r ts = true) (e : Bool)
    (ι : X ≃ Fin k) (s : X → Bool × ℕ) (hs : ∀ x, (s x).2 < ts.length) :
    ∀ t ∈ symbols r e ts ι s, t.length = r := by
  intro t hmem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hmem
  exact symbol_width hr (read_word hc (hs (ι.symm j))).1 e

omit [DecidableEq X] in
theorem print_words (hr : r ≤ 32) (hc : checkedSign r ts = true) (e : Bool)
    (ι : X ≃ Fin k) {T : X → Mat (Fin r)} (h : Capacity T 2)
    (s : X → Bool × ℕ) (hs : ∀ x, (s x).2 < ts.length) (ht : ∀ x, T x = marked r ts (s x)) :
    Print r e ι T (symbols r e ts ι s) := by
  refine ⟨h,List.length_ofFn,symbols_width hr hc e ι s hs,?_⟩
  funext x
  have hw := read_word hc (hs x)
  exact (ht x).trans (hw.2.symm.trans (turn_column hr hw.1 e _ (ι x) (symbols_at ι s x)).symm)

end SquareBand.Film
