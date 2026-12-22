module

public import XXZ.Spatial.Upper
public import XXZ.RebateOrder

/-!
# Isotropic secant from the spatial certificate on arbitrary selected states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

open Momentum

variable {ω : State} {K : ℝ}

theorem cap (h : Selected t K ω) (ht : 0 < t) : 2*Cx ω + Cz ω ≤ 0.342083 := by
  have hw := (h.min ht).1
  have he (a : Bool) : joint ω 0 (step a) = rho ω - 1/4 - Cz ω := by
    rw [← (h.edges ht a).2,checker,checker_formula hw,stagger_zero,stagger_step]
    ring
  have hv := (variational_bound t (2*t) (2*(2*t)) hw).trans (Spatial.upper ht)
  simp only [densityEnergy,pairs,he,Fintype.sum_bool,(h.edges ht _).1] at hv
  apply le_of_mul_le_mul_left _ ht
  linarith only [ht,hv]

theorem axial (h : Selected t K ω) (ht : 0 < t) (hk : 63*t ≤ 25*K) :
    1/1000 < bz ω := by
  have hp : 0 < K := by linarith
  have hu := cap h ht
  have hl := Bath.axis ht.le hp.le (by norm_num : (0:ℝ) < 0.1234) (by norm_num)
  rw [h.energy ht,Bath.formula] at hl
  norm_num at hl
  have hz : 0.13386 ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [hl,mul_le_mul_of_nonneg_left hu ht.le,ht,hk]
  have hx : Cx ω ≤ 0.104112 := by linarith only [hz,hu]
  have ha : 4*t*Cx ω/K ≤ 0.1653 := by
    rw [div_le_iff₀ hp]
    linarith only [ht,hk,mul_le_mul_of_nonneg_left hx ht.le]
  have hm := h.axis_test ht hp (by norm_num : (0:ℝ) < 0.54) ha (by norm_num)
  norm_num at hm
  linarith only [hm,hz]

theorem axis_all (ht : 0 < t) (hk : 63*t ≤ 25*K) (hw : Minimizes t K (2*K) ω) :
    1/1000 < bz ω := by
  obtain ⟨η,hη⟩ := select t K
  rw [Pulse.Axis.common ht (by linarith : 2*t < K) hw (hη.min ht)]
  exact axial hη ht hk

end XY.Square.Dots
