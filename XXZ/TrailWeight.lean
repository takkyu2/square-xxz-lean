module

public import XXZ.TrailChunks

/-!
# Summing a cost conditional on the exact family of large pieces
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

variable {D : X → Finset I} {F : X → ℝ}

def toll (J : Type) [Fintype J] (f : Finset (Finset I)) :=
  Real.exp (-(tax J * mass f))

theorem toll_sum (g : I → J → I) (m : ℕ) :
    ∑ f ∈ (long g m).powerset, toll J f ≤
      Real.exp (Fintype.card I * (2*Real.exp (-(m:ℝ)))) := by
  refine le_trans (le_of_eq ?_) (long_product g m)
  rw [prod_one_add]
  refine sum_congr rfl fun f _ => ?_
  simp only [toll,mass,Nat.cast_sum,← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum]

omit [Fintype J] in
theorem partition (g : I → J → I) (m : ℕ) (D : X → Finset I) (F : X → ℝ) :
    ∑ x, F x = ∑ f ∈ (long g m).powerset, event F (fun x => chunks g (D x) m = f) := by
  unfold event
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h : chunks g (D x) m ∈ (long g m).powerset :=
    mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem _ h]
  · simp
  intro y _ hy
  exact ite_eq_right (Ne.symm hy)

theorem distribute (hg : ∀ f ∈ (long g m).powerset,
    event F (fun x => chunks g (D x) m = f) ≤ Z * toll J f) (hz : 0 ≤ Z) :
    ∑ x, F x ≤ Z * Real.exp (Fintype.card I * (2*Real.exp (-(m:ℝ)))) := by
  rw [partition g m D]
  refine (sum_le_sum hg).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (toll_sum g m) hz

end XY.Square.Tracks
