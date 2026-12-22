module

public import XXZ.TowerCost
public import XXZ.NearShell

/-!
# Locality of single and iterated ladder commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
variable {i j k : X} {d e : Bool} {κ : Type} [Fintype κ] {x : κ → X}

theorem commute_out (ha : Touched i j A) (hi : k ≠ i) (hj : k ≠ j) (d : Bool) :
    adOp (ladder k d) A = 0 := by
  have he := ha (ladder k d) (fun b => ladder_commute hi d b) (fun b => ladder_commute hj d b)
  rw [adOp,he.eq,sub_self]

theorem local_ad (ha : Touched i j A) (k : X) (d : Bool) :
    Touched i j (adOp (ladder k d) A) := by
  by_cases hi : k = i
  · subst k
    exact Touched.commutator (fun _ h _ => h d) ha
  by_cases hj : k = j
  · subst k
    exact Touched.commutator (fun _ _ h => h d) ha
  rw [commute_out ha hi hj]
  exact fun _ _ _ => Commute.zero_right _

theorem ladder_comm (k : X) (d : Bool) (A : Op X) : ‖adOp (ladder k d) A‖ ≤ 2*‖A‖ := by
  apply (comm_norm ..).trans
  have he := mul_le_mul_of_nonneg_right (ladder_op_norm k d) (norm_nonneg A)
  linarith

theorem coll_comm (ha : Touched i j A) (hx : Function.Injective x) (d : Bool) :
    ‖adOp (collective x d) A‖ ≤ 4*‖A‖ := by
  let S := univ.filter fun l => x l ∈ ({i,j} : Finset X)
  have hs : S.card ≤ 2 := by
    have he : S.image x ⊆ ({i,j} : Finset X) := by
      intro y hy
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hl).2
    rw [← card_image_of_injective _ hx]
    exact (card_le_card he).trans (card_le_two)
  rw [collective,sum_ad]
  have hh : ∑ l, adOp (ladder (x l) d) A = ∑ l ∈ S, adOp (ladder (x l) d) A := by
    symm
    refine sum_subset (subset_univ S) fun l _ hl => ?_
    simp only [S,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,not_or] at hl
    exact commute_out ha hl.1 hl.2 d
  rw [hh]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun l _ => ladder_comm (x l) d A)).trans
  rw [sum_const,nsmul_eq_mul]
  have hs' : (S.card:ℝ) ≤ 2 := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_right hs' (norm_nonneg A)]

end XY.Square.Tower
