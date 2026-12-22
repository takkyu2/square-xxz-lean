module

public import XXZ.TrailSplit

/-!
# Exponential counting bound with one free starting position
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

def animalList (g : I → J → I) (k : ℕ) :=
  (univ : Finset (Finset I)).filter fun A => Animal g A ∧ A.card = k

def alphabet (J : Type) [Fintype J] : ℕ := (Fintype.card J+1)^2

theorem animal_count (g : I → J → I) (k : ℕ) :
    (animalList g k).card ≤ Fintype.card I * (alphabet J)^k := by
  let f (p : I × (Fin (2*k-2) → J)) := visited g p.1 (List.ofFn p.2)
  have hh : animalList g k ⊆ univ.image f := by
    intro A ha
    obtain ⟨⟨i,l,hl,_,he⟩,hk⟩ := (mem_filter.mp ha).2
    have hu : l.length = 2*k-2 := by omega
    obtain ⟨u,rfl⟩ : ∃ u : Fin (2*k-2) → J, l = List.ofFn u := by
      generalize 2*k-2 = m at *
      subst m
      exact ⟨l.get,(List.ofFn_get l).symm⟩
    exact mem_image.mpr ⟨(i,u),mem_univ _,hl⟩
  refine le_trans (card_le_card hh) (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,alphabet,← pow_mul]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

end XY.Square.Tracks
