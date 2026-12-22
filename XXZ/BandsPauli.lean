module

public import XXZ.BandsGram
public import XXZ.DotsRotate

/-!
# Staggered correlations, diagonal invariance and the positivity cone of two ladder products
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

def spot (ψ : Wave (Site L)) (i j : Site L) (a : Dye) : ℝ :=
  color L i * color L j * (ev ψ (Dots.spin i a * Dots.spin j a)).re

theorem spot_x (ψ : Wave (Site L)) (i j : Site L) :
    spot ψ i j .x = (ev ψ (sx i * sx j)).re := by
  simp only [spot,Dots.spin,Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul]
  rw [← mul_assoc,mul_assoc (color L i),color_unit,mul_one,← mul_assoc,color_unit,one_mul]

theorem spot_y (ψ : Wave (Site L)) (i j : Site L) :
    spot ψ i j .y = -(ev ψ (sy i * sy j)).re := by
  simp only [spot,Dots.spin,Matrix.smul_mul,Matrix.mul_smul,ev_smul]
  rw [mul_left_comm (color L j:ℂ),← mul_assoc,Complex.I_mul_I,neg_one_mul,
    Complex.neg_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_neg,
    ← mul_assoc,mul_assoc (color L i),color_unit,mul_one,← mul_assoc,color_unit,one_mul]

def links (ψ : Wave (Site L)) (i j : Site L) (a b : Bool) :=
  (ev ψ (ladder i a * ladder j b)).re

theorem links_dom (ψ : Wave (Site L)) (i j : Site L) (a b : Bool) :
    |links ψ i j a b| ≤ links (modulus ψ) i j a b := by
  simp only [links,ev,Complex.re_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun σ _ => ?_
  have aux (τ) : |(conj (ψ σ) * ψ τ).re| ≤ (conj (modulus ψ σ) * modulus ψ τ).re := by
    simpa [modulus,norm_mul] using Complex.abs_re_le_norm (conj (ψ σ) * ψ τ)
  simp only [← mulVec_mulVec,ladder_apply]
  split_ifs <;> first | exact aux _ | simp

theorem split_x (ψ : Wave (Site L)) (i j : Site L) :
    spot ψ i j .x = links ψ i j false false + links ψ i j true true +
      (links ψ i j true false + links ψ i j false true) := by
  simp only [spot_x,sx,Matrix.mul_add,Matrix.add_mul,ev_add,Complex.add_re,links]
  ring

theorem split_y (ψ : Wave (Site L)) (i j : Site L) :
    spot ψ i j .y = -(links ψ i j false false + links ψ i j true true) +
      (links ψ i j true false + links ψ i j false true) := by
  simp only [spot_y,sy,Matrix.mul_sub,Matrix.sub_mul,ev_sub,Complex.sub_re,links]
  ring

theorem spot_bound (ψ : Wave (Site L)) (i j : Site L) :
    |spot (modulus ψ) i j .y| ≤ spot (modulus ψ) i j .x := by
  have hp (a b) := (abs_nonneg _).trans (links_dom ψ i j a b)
  rw [split_x,split_y,abs_le]
  constructor <;> linarith [hp false true,hp true false,hp false false,hp true true]

theorem spot_mod (ψ : Wave (Site L)) (i j : Site L) (hb : 0 ≤ b) (ha : b ≤ a) :
    a * spot ψ i j .x + b * spot ψ i j .y ≤
    a * spot (modulus ψ) i j .x + b * spot (modulus ψ) i j .y := by
  have hp (c d) := (le_abs_self _).trans (links_dom ψ i j c d)
  rw [split_x,split_y,split_x,split_y]
  have hp' := hb.trans ha
  have hn := sub_nonneg.mpr ha
  linear_combination (a-b) * hp false false + (a-b) * hp true true +
    (a+b) * hp true false + (a+b) * hp false true

theorem spot_z (ψ : Wave (Site L)) (i j : Site L) :
    spot (modulus ψ) i j .z = spot ψ i j .z := by
  have hd := joint_modulus ψ i j
  have hi := number_modulus ψ i
  have hj := number_modulus ψ j
  simp only [joint_pure,pair_pure] at hd hi hj
  simp only [spot,Dots.spin,sz_eq,two_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,ev_add,ev_sub,Complex.add_re,Complex.sub_re,
    ev_one,mass_modulus,hi,hj,hd]

end XY.Square.Bands
