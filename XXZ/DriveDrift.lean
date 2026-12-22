module

public import XXZ.DrivePlaces

/-!
# Displacing a large window costs only two boundary strips
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

variable {ω : State}

theorem drift_window (hw : ω ∈ bounded) (x : Cell) (n : ℕ) :
    window (drift x ω) (square n) - window ω (square n) ≤ 2*block n (seamCost n x) := by
  rw [square_eq,window_mapped,window_mapped]
  let e := Equiv.addRight (project n x)
  let g (i j : Site n) := pair ω (liftSite n i) (liftSite n j)
  have hg : ∑ i, ∑ j, g (e i) (e j) = ∑ i, ∑ j, g i j := by
    simp only [Equiv.sum_comp e]
    exact Equiv.sum_comp e (fun i => ∑ j, g i j)
  have ha (i j : Site n) : pair (drift x ω) (liftSite n i) (liftSite n j) -
      g (e i) (e j) ≤ seamCost n x i + seamCost n x j := by
    have hb (i j : Cell) : |pair ω i j| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (mem_bounded.mp hw _)
    simp only [pair,drift,relabel_cons,relabel_nil]
    have hz : pair ω (x+liftSite n i) (x+liftSite n j) - g (e i) (e j) ≤ 2 := by
      unfold g
      linarith only [(abs_le.mp (hb (x+liftSite n i) (x+liftSite n j))).2,
        (abs_le.mp (hb (liftSite n (e i)) (liftSite n (e j)))).1]
    by_cases hi : liftSite n (i + project n x) = liftSite n i + x
    · by_cases hj : liftSite n (j + project n x) = liftSite n j + x
      · simp only [g,e,Equiv.coe_addRight,hi,hj,add_comm x,pair,sub_self,seamCost,ite_true,
          add_zero,le_refl]
      rw [seamCost,seamCost,ite_eq_left hi,ite_eq_right hj,zero_add]
      exact hz
    exact hz.trans (by rw [seamCost,ite_eq_right hi]; exact le_add_of_nonneg_right (seamCost_nonneg ..))
  change _ / (volume n)^2 - (∑ i, ∑ j, g i j) / (volume n)^2 ≤ _
  rw [← hg,← sub_div,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ha i j)
    (sq_nonneg _)).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,block_formula]
  have hv := (volume_pos n).ne'
  change (volume n * _ + volume n * _) / volume n^2 = _
  field_simp
  ring

theorem drift_box (ψ : Wave (Site L)) (x : Cell) :
    inBox L (translate L (-project L x) ψ) = drift x (inBox L ψ) := by
  funext w
  have he := move_moment (Equiv.addLeft (-project L x)) ψ (relabel (project L) (relabel (x+·) w))
  simpa only [inBox,translate,drift,relabel_comp,Function.comp_def,Equiv.coe_addLeft,project_add,neg_add_cancel_left] using he

end XY.Square.Drive
