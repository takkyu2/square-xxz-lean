module

public import XXZ.PinCayley

/-!
# Two-point lower estimate on the right half plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}

theorem compare (hd : DifferentiableOn ℂ F right) (hp : ∀ z ∈ right, F z ∈ right)
    (hx : 0 < x) (hz : z ∈ right) :
    ‖relative (F z) (F x)‖ ≤ ‖relative z x‖ := by
  let g := fun u => relative (F (openUp x u)) (F x)
  have h₀ : g 0 = 0 := by simp [g,relative,openUp]
  have hm : Set.MapsTo (openUp x) (ball 0 1) right := fun _ hu => opens hx hu
  have hh : DifferentiableOn ℂ (openUp x) (ball 0 1) :=
    (by fun_prop : DifferentiableOn ℂ (fun u : ℂ => (x:ℂ)*(1+u)) (ball 0 1)).div
      (by fun_prop) (fun _ hu => away hu)
  have ha := hd.comp hh hm
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    (ha.sub_const _).div (ha.add_const _) (fun u hu => plus_ne (hp _ (hm hu)) (hp _ (real_mem hx)))
  have hs : Set.MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [h₀]
    exact fun _ hu => ball_subset_closedBall (relative_mem (hp _ (hm hu)) (hp _ (real_mem hx)))
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hs (relative_mem hz (real_mem hx))
  rw [h₀,dist_zero_right,dist_zero_right,div_one,one_mul] at he
  unfold g at he
  rwa [unroll hx hz] at he

theorem ratio_cmp (hz : z ∈ right) (hw : w ∈ right) :
    ‖relative z w‖^2 = 1 - (4*z.re*w.re)/‖z+conj w‖^2 := by
  have h := norm_pos_iff.mpr (plus_ne hz hw)
  rw [relative,norm_div,div_pow]
  field_simp
  linarith only [boost z w]

theorem half_bound (hd : DifferentiableOn ℂ F right) (hp : ∀ z ∈ right, F z ∈ right)
    (hx : 0 < x) (hz : z ∈ right) :
    z.re*x*(F x).re ≤ (F z).re*‖z+(x:ℂ)‖^2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (compare hd hp hx hz) 2
  rw [ratio_cmp (hp _ hz) (hp _ (real_mem hx)),ratio_cmp hz (real_mem hx),
    sub_le_sub_iff_left,div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr
      (plus_ne hz (real_mem hx))) 2) (pow_pos (norm_pos_iff.mpr
        (plus_ne (hp _ hz) (hp _ (real_mem hx)))) 2),Complex.conj_ofReal,
        Complex.ofReal_re] at hs
  have h₁ : 0 < (F z).re := hp _ hz
  have h₂ : 0 < (F x).re := hp _ (real_mem hx)
  have hl : (F x).re ≤ ‖F z+conj (F x)‖ :=
    (by rw [Complex.add_re,Complex.conj_re]; linarith : (F x).re ≤ (F z+conj (F x)).re).trans
      (Complex.re_le_norm _)
  apply le_of_mul_le_mul_left _ h₂
  have h₃ : 0 < z.re := hz
  linarith only [hs,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le hl 2) (mul_pos h₃ hx).le]

end XY.Square.Pin
