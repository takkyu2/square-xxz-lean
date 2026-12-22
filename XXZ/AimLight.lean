module

public import XXZ.RibbonTop
public import XXZ.RibbonGain
public import XXZ.FaintCharge
public import XXZ.FaintPhase

/-!
# Orthogonal spin components and the phase multiplication estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}

def light (v : Wave X) (x : X) := 2*(ev v (ladder x false)).re

def shade (v : Wave X) (x : X) := 2*(ev v (ladder x false)).im

theorem x_light (v : Wave X) (x : X) : (ev v (pauliX x)).re = light v x := by
  rw [pauliX,← show (ladder x false)ᴴ = ladder x true from ladder_adj ..,
    ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,← two_mul]
  rfl

theorem w_light (v : Wave X) (x : X) : (ev v (W x)).re = light (Ray.quarter v) x := by
  rw [← quarter_ev,x_light]

theorem x_shade (v : Wave X) (x : X) : (ev v (pauliX x)).re = shade (Ray.quarter v) x := by
  simp [x_light,shade,quarter_ladder,light]

theorem light_bound (v : Wave X) (x : X) : |light v x| ≤ mass v := by
  rw [← x_light]
  exact Profile.x_le _ _

theorem shade_bound (v : Wave X) (x : X) : |shade v x| ≤ mass v := by
  obtain ⟨w,rfl⟩ := quarter_surjective X v
  rw [← x_shade,quarter_norm]
  exact Profile.x_le _ _

theorem bright (v : Wave X) (x : X) : 2*‖ev v (ladder x false)‖ ≤ light (modulus v) x := by
  rw [← x_light]
  exact modulus_point _ _

theorem rise (v : Wave X) (x : X) : light v x ≤ light (modulus v) x :=
  le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)) (bright _ _)

theorem clear (v : Wave X) (x : X) : shade (modulus v) x = 0 := by
  rw [shade,(fixed_ladder x false).real (plain_modulus v),mul_zero]

theorem sine_bound (v : Wave X) (x : X) (k : ℕ) :
    |shade (amplify v k) x - k*shade v x| ≤
      (k:ℝ)^2 * (light (modulus v) x - light v x) := by
  rw [shade,shade,light,light,mul_left_comm (k:ℝ),← mul_sub,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_left_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (sine ..) (by norm_num)

end XY.Square.Aim
