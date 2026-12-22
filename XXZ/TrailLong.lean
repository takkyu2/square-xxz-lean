module

public import XXZ.TrailSeries

/-!
# A product estimate over all large connected subsets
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

theorem long_sum (g : I → J → I) (m : ℕ) :
    ∑ A ∈ long g m, Real.exp (-(tax J*A.card)) ≤
      Fintype.card I * (2*Real.exp (-(m:ℝ))) := by
  let n := Fintype.card I+1
  let f := fun k (A : Finset I) =>
    if A ∈ animalList g k ∧ m ≤ k then Real.exp (-(tax J*A.card)) else 0
  have hh (k) : ∑ A, f k A ≤ Fintype.card I *
      (if m ≤ k then Real.exp (-2*(k:ℝ)) else 0) := by
    by_cases hk : m ≤ k
    · simpa only [f,hk,and_true,ite_true,← sum_filter,show univ.filter (· ∈ animalList g k) = animalList g k by ext; simp] using animal_cost g k
    simp [f,hk]
  calc
    _ ≤ ∑ k ∈ range n, ∑ A, f k A := by
      rw [sum_comm,long,sum_filter]
      apply sum_le_sum
      intro A _
      have hp (k) (_ : k ∈ range n) : 0 ≤ f k A := by unfold f; split <;> positivity
      split
      · rename_i ha
        refine le_trans ?_ (single_le_sum hp (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A))))
        simp [f,animalList,ha.1,ha.2]
      exact sum_nonneg hp
    _ ≤ _ := by
      refine (sum_le_sum (fun i _ => hh i)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (scalar_cost m n) (by positivity)

theorem long_product (g : I → J → I) (m : ℕ) :
    ∏ A ∈ long g m, (1 + Real.exp (-(tax J*A.card))) ≤
      Real.exp (Fintype.card I * (2*Real.exp (-(m:ℝ)))) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (long_sum g m))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun A _ => (add_comm ..).le.trans (Real.add_one_le_exp _))

end XY.Square.Tracks
