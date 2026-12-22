module

public import XXZ.TiltBonds

/-!
# Doped trial states from a collinear reference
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

theorem work (hw : TI ω) (hk : 0 ≤ 2*t+K) (hs : s^2 ≤ 1) (h : ℝ) :
    h * (amplitude ω).re * s - (2*t+K) * s^2 ≤
    pressure t K (2*K+h) - h/2 + densityEnergy t K (2*K) ω := by
  obtain ⟨a,b,hu,_,hd⟩ := choose_angle (c := Real.sqrt (1-s^2)) (d := s)
    (by rw [Real.sq_sqrt (by linarith)]; ring)
  have hn : a^2 + (-b)^2 = 1 := by simpa using hu
  have he := uniform_cost hw hu hk
  rw [hd] at he
  have hp := variational_bound t K (2*K+h) (hw.spin hu)
  have hm := variational_bound t K (4*K-(2*K+h)) (hw.spin hn)
  rw [pressure_holes] at hm
  simp only [densityEnergy,spin_number hw.1 hu,spin_number hw.1 hn] at hp hm he ⊢
  unfold Neel.sine at hd
  linear_combination hp/2 + hm/2 + he/2 - (h*(amplitude ω).re)*hd

theorem extra (hk : 2*t ≤ K) (hw : TI ω) (hη : TI η)
    (he : densityEnergy t (2*t) (2*(2*t)) ω ≤ densityEnergy t (2*t) (2*(2*t)) η) :
    densityEnergy t K (2*K) ω ≤ densityEnergy t K (2*K) η + (K-2*t) := by
  have hz : centeredZ ω - centeredZ η ≤ 1 := by linarith [(z_bounds hw).2,(z_bounds hη).1]
  unfold centeredZ at hz
  unfold densityEnergy at he ⊢
  linear_combination he + (K-2*t)*hz

theorem project_mag (hw : PeriodicMin t K (2*K) 1 ω) :
    ∃ η, TI η ∧ (amplitude η).re = mag ω ∧
      densityEnergy t (2*t) (2*(2*t)) η =
        densityEnergy t (2*t) (2*(2*t)) (cellMean 1 ω) := by
  obtain ⟨a,b,hu,hc,hd⟩ := choose_angle (c := 0) (d := -1) (by norm_num)
  have hl : Even (1+3 : ℕ) := by decide
  have hp := mean_ti (meridian_period hl hu hw.1)
  refine ⟨_,hp,?_,?_⟩
  · have he (x : Cell) : sx (meridian a b ω) x = stagger x * (occAt ω x - 1/2) := by
      rw [meridian_x hw.1.1,hc,hd,sz]
      have hocc : occAt ω x = (corr ω x x).re := by
        change (corr ω (x+0) (x+0)).re = _
        rw [add_zero]
      rw [hocc]
      ring
    have ham (η : State) : (amplitude (cellMean 1 η)).re =
        block 1 fun i => sx η (liftSite 1 i) := by
      simp only [amplitude,mean_word,atPos,block,Shifts.word,plane,relabel,
        List.map_cons,List.map_nil,add_zero,Complex.re_sum,Complex.smul_re,sx]
    rw [ham,mag_formula]
    simp only [he,mul_sub,block,smul_eq_mul,sum_sub_distrib,← mul_assoc,← sum_mul]
    have hz := color_zero hl
    simp only [block,smul_eq_mul,color] at hz
    simp only [color]
    rw [hz,zero_mul,sub_zero]
  rw [energy_cost _ hp,energy_cost _ hw.2.1]
  simp only [mean_cost,meridian_cost hu hw.1.1]

end Axis

end XY.Square.Pulse
