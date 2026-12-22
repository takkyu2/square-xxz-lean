module

public import XXZ.BandsOrder

/-!
# Pointwise signs of the zeroth-moment kernels without choosing a number sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}

theorem moment_zero (hl : Even (L+3)) (ht : 0 < t)
    (hg : Ground t K (2*K) L ψ) (q : Bool) (x : Cell) :
    modeCost hg q x 0 = kernel q (inBox L ψ) x := by
  rw [modeCost,coeff,two,atOp_power,pow_zero,mul_one,← read_axis hl (hg.invariant ht) hg.1 q 0,
    zero_add]

theorem spot_cost (hg : Ground t K (2*K) L ψ) (q : Bool) (x : Cell) :
    4 * modeCost hg q x 0 = spot ψ 0 (project L x) (if q then .z else .x) := by
  rw [modeCost,coeff,two,atOp_power,pow_zero,mul_one]
  cases q
  · simp only [axis,Bool.false_eq_true,ite_false,spinX,spot_x,sx,Matrix.smul_mul,Matrix.mul_smul,
      ev_smul,Complex.re_ofReal_mul,add_comm (ladder _ true)]
    ring
  simp only [axis,ite_true,spot,Dots.spin,z_factor,two_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_add,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem order_x (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (x : Cell) :
    0 ≤ modeCost hg false x 0 := by
  have he := spot_cost hg false x
  change _ = spot _ _ _ .x at he
  linarith only [he,positive_x hl ht hk hg 0 (project L x)]

theorem order_axis (hl : Even (L+3)) (ht : 0 < t) (ha : 2*t ≤ K)
    (hg : Ground t K (2*K) L ψ) (x : Cell) :
    modeCost hg false x 0 ≤ modeCost hg true x 0 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [spot_cost,spot_cost]
  exact easy_axis hl ht ha hg _ _

theorem order_plane (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K) (ha : K ≤ 2*t)
    (hg : Ground t K (2*K) L ψ) (x : Cell) :
    |modeCost hg true x 0| ≤ modeCost hg false x 0 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← abs_of_pos (show (0:ℝ)<4 by norm_num),← abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num),
    spot_cost,spot_cost]
  exact easy_plane hl ht hk ha hg _ _

theorem order_iso (hl : Even (L+3)) (ht : 0 < t)
    (hg : Ground t (2*t) (2*(2*t)) L ψ) (x : Cell) :
    modeCost hg false x 0 = modeCost hg true x 0 :=
  (order_axis hl ht le_rfl hg x).antisymm
    ((le_abs_self _).trans (order_plane hl ht (by positivity) le_rfl hg x))

end XY.Square.Bands
