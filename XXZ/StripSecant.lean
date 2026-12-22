module

public import XXZ.DotsSecant
public import XXZ.SheetData.HighLower
public import XXZ.SheetData.PlaneLower

/-!
# Longitudinal long-range order from the alternating strip and spatial upper bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Momentum Pulse.Axis

variable {ω : State} {t K : ℝ}

theorem strip_lower (h : Selected t K ω) (ht : 0 < t) (hk : 12*t ≤ 5*K) :
    3/1000 < bz ω := by
  have hp : 0 < K := by linarith
  have hu := cap h ht
  have hl := SquareBand.Input.High.line ht.le hp.le
  rw [h.energy ht] at hl
  norm_num at hl
  have hz : 0.137070 ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [hl,mul_le_mul_of_nonneg_left hu ht.le,ht,hk]
  have hx : Cx ω ≤ 0.1025065 := by linarith only [hz,hu]
  have ha : 4*t*Cx ω/K ≤ 0.170845 := by
    rw [div_le_iff₀ hp]
    linarith only [ht,hk,mul_le_mul_of_nonneg_left hx ht.le]
  by_cases hd : 4*t*Cx ω/K ≤ 0.17
  · have hh := h.axis_test ht hp (by norm_num : (0:ℝ) < 0.549) hd (by norm_num)
    norm_num at hz hh
    linarith only [hz,hh]
  have hw : (4*t)^2 ≤ K^2*2.778 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 4*t)
      (show 4*t ≤ K*5/3 by linarith) 2,sq_nonneg K]
  have hh := h.axis_gain ht hp (by norm_num : (0:ℝ) < 0.549) ha (by norm_num) 0.014 hw
  have hg := gain_bound (le_of_not_ge hd) ha (by norm_num) (by norm_num) 2.778
    (by norm_num : (0:ℝ) ≤ 0.014)
  norm_num at hz hh hg
  linarith only [hz,hh,hg]

theorem strip_axis (ht : 0 < t) (hk : 12*t ≤ 5*K) (hw : Minimizes t K (2*K) ω) :
    3/1000 < bz ω := by
  obtain ⟨η,hη⟩ := select t K
  rw [Pulse.Axis.common ht (by linarith : 2*t < K) hw (hη.min ht)]
  exact strip_lower hη ht hk

end XY.Square.Dots
