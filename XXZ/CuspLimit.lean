module

public import XXZ.CuspIdentity

/-!
# The supporting face selected from the easy-axis side has maximal longitudinal order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

def Selected (t : ℝ) (ω : State) :=
  Minimizes t (2*t) (2*(2*t)) ω ∧
    ∀ ξ, Minimizes t (2*t) (2*(2*t)) ξ → centeredZ ω ≤ centeredZ ξ

theorem trade (ht : 0 < t) (he : Top t η) (hm : 0 < M t (2*t) (2*(2*t)))
    (hw : Minimizes t (2*t) (2*(2*t)) ω) :
    bonus η * condensate ω ≤ (centeredZ ω - floorZ η) * Neel.radius t ^ 2 := by
  have h := ((condensate_limit hw.1).const_mul (bonus η)).sub_const
    ((centeredZ ω - floorZ η) * Neel.radius t ^ 2)
  have hc := (Instrument.cost_tends (3*Real.sqrt ((2*t+2*t)/t))).const_mul (bonus η)
  rw [mul_zero] at hc
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto' h hc fun L => ?_)
  simpa only [residual,mean_of_ti hw.1] using! extremal ht he hm hw L

theorem order (ht : 0 < t) (hw : Selected t ω) :
    bz ω = M t (2*t) (2*(2*t))^2 / 4 := by
  have h := Corner.law ht hw.1
  rcases (M_nonneg t (2*t) (2*(2*t))).eq_or_lt with he|hm
  · rw [← he] at h ⊢
    nlinarith only [h,(condensate_range hw.1.1).1,(bz_range hw.1.1).1]
  obtain ⟨η,hη,hm',_⟩ := M_attained t (2*t) (2*(2*t))
  have hy : Top t η := ⟨hη.1,hm'⟩
  obtain ⟨ξ,hξ,hv⟩ := realized ht hy
  have hl := hw.2 _ hξ
  rw [hv] at hl
  have hc := (trade ht hy hm hw.1).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sq_nonneg _))
  have ha := nonpos_of_mul_nonpos_right hc (bonus_pos ht hy hm)
  linarith only [h,ha,(condensate_range hw.1.1).1]

end XY.Square.Cusp
