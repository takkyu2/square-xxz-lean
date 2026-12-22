module

public import XXZ.TowerTouch

/-!
# Only bonds incident to the ladder contribute to its energy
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
variable {κ : Type} [Fintype κ]

def cut (i : Site L) := univ.image (fromNode i)

theorem cut_bound (i : Site L) : ((cut i).card : ℝ) ≤ 4 := by
  exact_mod_cast (show (cut i).card ≤ 4 from card_image_le.trans (by simp))

def edge (t K μ h : ℝ) (u : XY.Square.Near.Edge L) := XY.Square.Near.term t K μ h u.1 (dst u)

theorem incident (t K μ h : ℝ) (i : Site L) (d : Bool) :
    adOp (ladder i d) (fieldOp t K μ h L) =
      ∑ u ∈ cut i, adOp (ladder i d) (edge t K μ h u) := by
  have he : fieldOp t K μ h L = ∑ u : XY.Square.Near.Edge L, edge t K μ h u := by
    rw [Fintype.sum_prod_type,XY.Square.Near.split]; rfl
  rw [he,ad_sum]
  symm
  refine sum_subset (subset_univ _) fun u _ hu => ?_
  obtain ⟨ha,hb⟩ := outside u hu
  exact commute_out (term_local t K μ h u.1 (dst u)) ha hb _

theorem edge_first (t K μ : ℝ) (hh : |h| ≤ 1) (i : Site L) (d : Bool) :
    ‖adOp (ladder i d) (fieldOp t K μ h L)‖ ≤ 8*magnitude t K μ := by
  rw [incident]
  apply (norm_sum_le ..).trans
  have he (u : XY.Square.Near.Edge L) :
      ‖adOp (ladder i d) (edge t K μ h u)‖ ≤ 2*magnitude t K μ :=
    (ladder_comm ..).trans (mul_le_mul_of_nonneg_left (term_le hh t K μ u.1 (dst u)) (by norm_num))
  apply (sum_le_sum (fun u _ => he u)).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (cut_bound i) (positive t K μ).le]

theorem edge_second (t K μ : ℝ) (hh : |h| ≤ 1) (i : Site L) (d e : Bool)
    {x : κ → Site L} (hx : Function.Injective x) :
    ‖adOp (collective x e) (adOp (ladder i d) (fieldOp t K μ h L))‖ ≤ 32*magnitude t K μ := by
  rw [incident,ad_sum]
  apply (norm_sum_le ..).trans
  have he (u : XY.Square.Near.Edge L) :
      ‖adOp (collective x e) (adOp (ladder i d) (edge t K μ h u))‖ ≤ 8*magnitude t K μ := by
    apply (coll_comm (local_ad (term_local t K μ h u.1 (dst u)) _ _) hx _).trans
    linarith only [ladder_comm i d (XY.Square.Near.term t K μ h u.1 (dst u)),term_le hh t K μ u.1 (dst u)]
  apply (sum_le_sum (fun u _ => he u)).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (cut_bound i) (positive t K μ).le]

end XY.Square.Tower
