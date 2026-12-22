module

public import XXZ.LoomRules

/-!
# Disjoint pairs of observed exterior words for either seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)


theorem across_words {T : Type} [Fintype T] (W : T → Wing ℤ) (hi : Function.Injective W)
    (A : T × T → ℝ) (e : ℝ)
    (ha : ∀ i j, p.Cell b k (hop k) (hop k) (rowH (W i) (W j) 1 0) (A (i,j)))
    (he : 2*e ≤ ∑ i, ∑ j, A (i,j)) : p.Across b k e := by
  refine p.prices b (D:=univ) (z:=fun t : T × T => rowH (W t.1) (W t.2) 1 0) (A:=A)
    ?_ (fun t _ => ha t.1 t.2) ?_
  · intro i _ j _ eq
    obtain ⟨_,hl,hr⟩ := rowH_inj eq
    exact Prod.ext (hi hl) (hi hr)
  rwa [Fintype.sum_prod_type]

def center : Bar 7 := XY.Square.Weld.dot (3:Fin 7).castSucc

theorem into_words {T : Type} [Fintype T] (W : T → Wing ℤ) (hi : Function.Injective W)
    (A : T × T → ℝ) (s : ℕ) (e : ℝ)
    (ha : ∀ i j, p.Cell b k (send k s center) (mark k (-center)) (rowV (W i) (W j) 1) (A (i,j)))
    (he : e ≤ ∑ i, ∑ j, A (i,j)) : p.Into b k s e := by
  refine p.prices b (D:=univ) (z:=fun t : T × T => rowV (W t.1) (W t.2) 1) (A:=A)
    ?_ (fun t _ => ha t.1 t.2) ?_
  · intro i _ j _ eq
    obtain ⟨_,hl,hr⟩ := rowV_inj eq
    exact Prod.ext (hi hl) (hi hr)
  rwa [Fintype.sum_prod_type]

def words : Fin 3 → Wing ℤ := ![(0,0,0),(0,1,0),(1,0,0)]

theorem words_inj : Function.Injective words := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end XY.Square.Weld.Loom
