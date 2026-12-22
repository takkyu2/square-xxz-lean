module

public import XXZ.FilmEnds

/-!
# The signed Pauli basis and the open square Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


abbrev Axis := Fin 3
abbrev Weights := Axis → ℝ
abbrev Row (m : ℕ) := Fin m → Bool
abbrev Grid (n m : ℕ) := Fin n → Row m
abbrev Slots (m : ℕ) := Fin m × Axis

def letter (a : Axis) : Mat Bool :=
  Matrix.of fun x y =>
    if a = 0 then if x = y then if x then -1 else 1 else 0
    else if x = y then 0 else if a = 1 ∨ x then 1 else -1

theorem letter_norm (a : Axis) : NormBound (letter a) 1 := by
  apply SizeBound.norm _ zero_le_one
  constructor <;> intro x <;> fin_cases a <;> cases x <;>
    norm_num [letter,Fintype.sum_bool]

theorem scaled_bound (c : ℝ) (a : Axis) :
    NormBound (Real.sqrt c • letter a) (Real.sqrt c) := by
  refine ⟨Real.sqrt_nonneg _,fun u => ?_⟩
  have h := (letter_norm a).2 u
  rw [one_pow,one_mul] at h
  rw [Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

def touch [DecidableEq I] (j : Weights) (x y : I) : Mat (I → Bool) :=
  ∑ a, j a • (atOne x (letter a) * atOne y (letter a))

def sideSpin (p : Fin m) (h : Fin n) (a : Axis) : Mat (Grid n m) :=
  atOne h (atOne p (letter a))

def edge (j : Weights) (p q : Fin m) (h l : Fin n) : Mat (Grid n m) :=
  ∑ a, j a • (sideSpin p h a * sideSpin q l a)

def root (j : Weights) (i : Slots m) : ℝ := Real.sqrt (j i.2)

def line (j : Weights) (m : ℕ) : Half (Slots m) (Row m) :=
  ⟨-(∑ i : Span m, touch j (fromIx i) (toIx i)),
    fun i => atOne i.1 (root j i • letter i.2)⟩

theorem line_norm (j : Weights) (i : Slots m) :
    NormBound ((line j m).port i) (root j i) :=
  atOne_bound (scaled_bound _ _) _

theorem rung_edge {j : Weights} (hj : ∀ a, 0 ≤ j a) (m : ℕ) (h l : Fin n) :
    rung (line j m) h l = ∑ p, edge j p p h l := by
  simp only [rung,line,Fintype.sum_prod_type,map_smul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,root,Real.mul_self_sqrt (hj _),edge,sideSpin]

theorem grow_edge {j : Weights} (hj : ∀ a, 0 ≤ j a) (m n : ℕ) [NeZero n] :
    (grow (line j m) n).core =
      -((∑ h : Fin n, ∑ i : Span m, edge j (fromIx i) (toIx i) h h) +
        ∑ i : Span n, ∑ p : Fin m, edge j p p (fromIx i) (toIx i)) := by
  simp only [grow,rung_edge hj]
  simp only [line,touch,map_neg,map_sum,map_smul,map_mul,sideSpin,edge,
    Finset.sum_neg_distrib,neg_add,sub_eq_add_neg]

end SquareBand.Film
