module

public import XXZ.NetworkSlope

/-!
# Two-sided detection of second variation by a small real tilt
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

theorem current_bound (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) (ht : 0 < t) (hu : t < 1/2) :
    |currentAt d J X Y t / t - form d J hX Y| ≤ (∑ i, |Y i|) * (error p*t) := by
  rw [currentAt,form,sum_div,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_div_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (slope_bound h hm J hX hc i ht hu) (abs_nonneg _)

theorem gain_upper (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) (ht : 0 < t) (hu : t < 1/2) :
    gain d J X (t • Y) ≤ t^2 * (form d J hX Y + (∑ i, |Y i|) * (error p*t)) := by
  have hh := current_support d J hm X Y t 0
  rw [zero_smul,h.price J hm hX] at hh
  have ha := (abs_le.mp (current_bound h hm J hX hc ht hu)).2
  have he := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp ha)
  rw [gain]
  linarith only [hh,mul_le_mul_of_nonneg_left he ht.le]

theorem gain_nonneg (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) (t : ℝ) : 0 ≤ gain d J X (t • Y) := by
  have hh := current_support d J hm X Y 0 t
  simpa [gain,currentAt,h.price J hm hX,axis_zero h hm J hX] using hh

theorem gain_lower (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) (ht : 0 < t) (hu : t < 1/2) :
    t^2 * (form d J hX Y - (∑ i, |Y i|) * (error p*t)) ≤ gain d J X ((2*t) • Y) := by
  have hh := current_support d J hm X Y t (2*t)
  have hz := gain_nonneg h hm J hX Y t
  have ha := (abs_le.mp (current_bound h hm J hX hc ht hu)).1
  have he := (le_div_iff₀ ht).mp (show form d J hX Y - (∑ i, |Y i|) * (error p*t) ≤
      currentAt d J X Y t / t by linarith only [ha])
  unfold gain at hz ⊢
  linarith only [hh,hz,mul_le_mul_of_nonneg_left he ht.le]

end XY.Square.Network
