module

public import XXZ.DotsPressure
public import XXZ.DotsRotate
public import XXZ.BandsEqual
public import XXZ.BandsAssemble

/-!
# Spectral moments of the invariant vector on isotropic boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

abbrev gap (w : World) := liftCost w.t (2*w.t) w.ψ

theorem turn (hi : w.Iso) {U : Op (Site w.L)} (hu : Permutes U) (A : Op (Site w.L)) :
    ev w.ψ (act U A) = ev w.ψ A :=
  (ev_post ..).symm.trans (Poles.unique w.hl w.ht (by have := w.ht; positivity)
    (w.at_iso hi) (lift_ground (w.at_iso hi) w.hl hu) A)

theorem invariant {U : Op (Site w.L)} (hu : Permutes U) (n : ℕ) :
    act U (gap w ^ n) = gap w ^ n := by
  have h : act U (gap w) = gap w := by
    simp only [gap,liftCost,shifted,act_sub,box_eq,act_sum,indexed,Dots.bond w.hl,act_smul,
      hu.2,hu.1.one]
  induction n with
  | zero => rw [pow_zero,hu.1.one]
  | succ n ih => rw [pow_succ,hu.1.act_mul,ih,h]

def spectral (w : World) (p : Cell) (n : ℕ) (a : Dye) :=
  (ev w.ψ (ink w 0 a * gap w ^ n * ink w p a)).re

theorem spectral_xy (w : World) (hi : w.Iso) (p : Cell) (n : ℕ) :
    spectral w p n .x = spectral w p n .y := by
  obtain ⟨U,h,he⟩ := exchangeXY w.L
  rw [spectral,← turn hi h,h.1.act_mul,h.1.act_mul,invariant h,ink,ink,he,he]
  rfl

theorem scaled (q : Bool) (i : Site L) :
    (color L i:ℂ) • Dots.spin i (if q then .z else .x) = (2:ℂ) • axis q i := by
  cases q
  · simp only [axis,Bool.false_eq_true,ite_false,Dots.spin,smul_smul,cunit,one_smul,
      spinX,Pulse.Iso.sx,add_comm (ladder _ true)]
    norm_num [smul_smul]
  simp only [axis,ite_true,Dots.spin,z_factor,smul_comm (color L i:ℂ) (2:ℂ)]

theorem spin_cost (w : World) (hi : w.Iso) (q : Bool) (p : Cell) (n : ℕ) :
    stagger p * spectral w p n (if q then .z else .x) = 4 * modeCost (w.at_iso hi) q p n := by
  have hc : color w.L 0 * color w.L (Dots.point w p) = stagger p := by
    rw [paint,← mul_assoc,color_unit,one_mul]
  rw [spectral,ink,ink,Dots.point,project_zero,← hc,modeCost,coeff,two,atOp_power]
  have he := congrArg (fun B => (ev w.ψ B).re) (congrArg₂ (· * ·)
    (congrArg (· * (gap w)^n) (scaled q (0:Site w.L))) (scaled q (Dots.point w p)))
  simp only [Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul,two_smul,
    Matrix.mul_add,Matrix.add_mul,ev_add,Complex.add_re,Dots.point,gap] at he
  unfold gap Dots.point
  rw [mul_comm (color w.L 0),mul_assoc]
  rw [he,liftCost,shifted]
  ring

theorem average (w : World) (hi : w.Iso) (p : Cell) (n : ℕ) :
    stagger p * (spectral w p n .x + spectral w p n .y + spectral w p n .z) =
      12 * mixedCost (w.at_iso hi) (1/3) p n := by
  rw [← spectral_xy w hi,mul_add,mul_add,mixedCost]
  have hx : stagger p * spectral w p n .x = _ := spin_cost w hi false p n
  have hz : stagger p * spectral w p n .z = _ := spin_cost w hi true p n
  rw [hx,hz]
  ring

end XY.Square.Bands.Spins
