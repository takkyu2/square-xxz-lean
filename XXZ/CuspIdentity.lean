module

public import XXZ.CuspOrbit

/-!
# A local affine observable controls the condensate on the entire minimizing face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem equality (ht : 0 < t) (he : Top t η) (hw : Point t 1 ω) :
    bonus η * condensate (cellMean 1 ω) =
      (centeredZ (cellMean 1 ω) - floorZ η) * Neel.radius t ^ 2 := by
  obtain ⟨a,b,z,hs,hz,rfl⟩ := mem_orbit.mp ((orbit_eq ht (by decide) he).mp hw)
  have hh : amplitude (meridian a b η) = ((Neel.cosine a b * Neel.radius t : ℝ) : ℂ) := by
    apply Complex.ext
    · change sx _ 0 = _
      rw [meridian_x he.1.1.1,(he.base ht).1,(he.base ht).2.2,mul_zero,sub_zero,Complex.ofReal_re]
    change sy _ 0 = _
    rw [meridian_y hs he.1.1.1,(he.base ht).2.1,Complex.ofReal_im]
  rw [post ht he hs hz,hw.condensed ht (by positivity),ray,phase_amplitude,hh,norm_mul,hz,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

def residual (t : ℝ) (η : State) (L : ℕ) (ω : State) :=
  bonus η * window (cellMean 1 ω) (square L) -
  (centeredZ (cellMean 1 ω) - floorZ η) * Neel.radius t ^ 2

theorem affine (h : Mid ω η ξ) : centeredZ ω = (centeredZ η + centeredZ ξ)/2 := by
  rw [← h.eq]
  simp only [centeredZ,pairs,Fintype.sum_bool,joint,rho,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  ring

theorem extremal (ht : 0 < t) (he : Top t η) (hm : 0 < M t (2*t) (2*(2*t)))
    (hw : Minimizes t (2*t) (2*(2*t)) ω) (L : ℕ) :
    residual t η L ω ≤ bonus η * (3*Real.sqrt ((2*t+2*t)/t) / (2*((L:ℝ)+3))) := by
  have hc : Continuous (residual t η L) := by
    unfold residual window centeredZ rho pairs joint corr cellMean
    fun_prop
  have hd (u v w : State) (h : Mid w u v) :
      residual t η L w = (residual t η L u + residual t η L v)/2 := by
    unfold residual
    rw [window_mid _ (mean_mid 1 h),affine (mean_mid 1 h)]
    ring
  obtain ⟨ξ,hξ,h,hp⟩ := peak (compact_min t (2*t) (2*(2*t)) 1) (periodic_of_min hw 1) hc hd
  have hu : Point t 1 ξ := ⟨hξ,hp⟩
  refine h.trans ?_
  rw [residual,← equality ht he hu,← mul_sub]
  exact mul_le_mul_of_nonneg_left (Instrument.pair_error ht (by positivity) hu.min.2 L)
    (bonus_pos ht he hm).le

end XY.Square.Cusp
