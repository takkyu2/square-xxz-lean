module

public import XXZ.MirrorRay
public import XXZ.Skew

/-!
# Midpoint inequality for the spin orthogonal to the source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror

open Finset Matrix
open scoped ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ} {t K h E s : ℝ} {z : ℂ}
  {ψ φ : Wave (Site L)}


theorem cross_sub (P A B : Op I) :
    cross P (A-B) (A-B) = cross P A A + cross P B B - cross P A B - cross P B A := by
  simp only [cross,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem cross_midpoint (P A B : Op I) (hp : P.PosSemidef) :
    2 * cross P A B ≤ cross P A A + cross P B B := by
  have hl := reflected_nonneg hp (A-B)
  have he := cross_symm P A B
  rw [hp.isHermitian.eq] at he
  rw [cross_sub,he] at hl
  linarith

open Upper

theorem Cut.along_y (d : Cut X I) (i j : I) (v : Wave X) :
    (ev v (W (d.l i) * W (d.r j))).re = cross (d.pack v) (skew i) (skew j) := by
  have he (b c : Bool) :
      (ev v (ladder (d.l i) b * ladder (d.r j) c)).re =
        cross (d.pack v) (ladder i b) (ladder j (!c)) := by
    rw [((d.act_l i b).mul (d.act_r j c)).ev,mul_one,one_mul]
  rw [W,W,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,ev_smul,neg_one_mul]
  simp only [Matrix.sub_mul,Matrix.mul_sub,ev_sub,Complex.neg_re,Complex.sub_re,he,skew_eq,
    Bool.not_false,Bool.not_true]
  simp only [cross,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem y_reflection (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K) (hb : |K| ≤ 2*t)
    (hh : 0 < h) (hg : FieldGround t K (2*K) h E L ψ) (a : Bool) (u x y : Site L)
    (hx : near a u x) (hy : near a u y) :
    2 * (ev ψ (W x * W (flip a u y))).re ≤
      (ev ψ (W x * W (flip a u x))).re + (ev ψ (W y * W (flip a u y))).re := by
  let d := line hp a u
  let i := (⟨x,hx⟩ : {z // near a u z})
  let j := (⟨y,hy⟩ : {z // near a u z})
  have he (k l) : (ev ψ (W (d.l k) * W (d.r l))).re =
      cross (left (d.pack ψ)) (skew k) (skew l) := by
    rw [ray ht hb hh hg (first_ground hp ht hk hg a u)]
    exact (d.along_y _ _ (d.first ψ)).trans (by rw [Cut.pack_first])
  have hu := cross_midpoint _ (skew i) (skew j) (left_pos (d.pack ψ))
  rw [← he,← he,← he] at hu
  exact hu

end XY.Square.Mirror
