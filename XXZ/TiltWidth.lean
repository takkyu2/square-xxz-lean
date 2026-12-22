module

public import XXZ.TiltWork

/-!
# A variational upper bound on the field interval of half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

variable {m : Table X} {p q h : ℝ}

theorem work_bound (hw : TI ω) (he : densityEnergy t K (2*K) ω ≤
    -pressure t K (2*K) + (K-2*t)) (hk : 0 < 2*t+K) (hh : |h| ≤ 2*(2*t+K)) :
    h^2 * (amplitude ω).re^2 ≤
      4*(2*t+K)*(pressure t K (2*K+h) - pressure t K (2*K) - h/2 + (K-2*t)) := by
  let s := h * (amplitude ω).re / (2*(2*t+K))
  have h0 : 0 < 2*(2*t+K) := by positivity
  have hx : |(amplitude ω).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hw.1.bound _)
  have hs : |s| ≤ 1 := by
    unfold s
    rw [abs_div,abs_mul,abs_of_pos h0,div_le_iff₀ h0,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg h) hx).trans hh
  have hy := work hw hk.le (show s^2 ≤ 1 by nlinarith [sq_abs s,abs_nonneg s]) h
  have hy' : 2*(2*t+K)*s = h*(amplitude ω).re := mul_div_cancel₀ _ h0.ne'
  have hr := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mpr hy')
  linear_combination (4*(2*t+K))*hy + (4*(2*t+K))*he + hr

theorem tilt (ht : 0 < t) (hk : 2*t ≤ K) (hw : Minimizes t K (2*K) ω)
    (hh : |h| ≤ 2*(2*t+K)) :
    h^2 * max (bz ω) (M t (2*t) (4*t)^2/4) ≤
      4*(2*t+K)*(pressure t K (2*K+h) - pressure t K (2*K) - h/2 + (K-2*t)) := by
  have hK : 0 < K := by linarith
  have hK' : 0 < 2*t+K := by linarith
  rw [mul_max_of_nonneg _ _ (sq_nonneg h),max_le_iff]
  constructor
  · obtain ⟨ξ,hξ,hm⟩ := maximum t K
    obtain ⟨η,hη,hx,hy⟩ := project_mag hξ.min
    have hz := extra hk hη hξ.min.2.1 hy.le
    rw [hξ.min.2.pressure] at hz
    have hu : bz ω ≤ (amplitude η).re ^ 2 := by
      rw [hx]
      simpa only [mean_of_ti hw.1] using above ht hK (periodic_of_min hw 1) hm
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg h)).trans (work_bound hη hz hK' hh)
  obtain ⟨η,hη,hx,_⟩ := M_attained t (2*t) (2*(2*t))
  have hz := extra hk hη.1.1 hw.1 (hη.1.2 _ hw.1)
  rw [hw.pressure] at hz
  rw [show 4*t = 2*(2*t) by ring,← hx,transverse_eq hη.1.1.1,
    show (2*(amplitude η).re)^2/4 = (amplitude η).re^2 by ring]
  exact work_bound hη.1.1 hz hK' hh

theorem width_upper (ht : 0 < t) (hk : 2*t ≤ K) (hw : Minimizes t K (2*K) ω) :
    width t K ^ 2 * max (bz ω) (M t (2*t) (4*t)^2/4) ≤ 4*(K^2-(2*t)^2) := by
  have hb : pressure t K (2*K) ≤ 2*t+K := by
    have hf := pressure_cap ht K (2*K) hw.1
    rw [hw.pressure] at hf
    have he := (z_bounds hw.1).1
    unfold centeredZ at he
    have hn : 0 ≤ 2*t+K := by linarith
    linear_combination hf + (2*t+K)*he
  have hu := width_bounds t K
  have hh : |width t K| ≤ 2*(2*t+K) := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
  have hf := tilt ht hk hw hh
  rw [(plateau_exact t K _).mpr (abs_of_nonneg hu.1).le] at hf
  linarith only [hf]

end Axis

end XY.Square.Pulse
