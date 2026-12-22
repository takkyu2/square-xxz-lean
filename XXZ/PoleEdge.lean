module

public import XXZ.PoleCut

/-!
# The centered bond on either side and across a reflection plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B H : Op X}
  {L : ℕ} {t K u : ℝ} {ψ : Wave (Site L)}

theorem center (i j : X) (t K : ℝ) :
    piece t K (2*K) i j =
    (-(t:ℂ)) • (hop i j + hop j i) + (K:ℂ) • (spinZ i * spinZ j) +
      (((-K/4:ℝ)):ℂ) • 1 := by
  simp only [piece,spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one]
  push_cast
  module

theorem twin_z (d : Cut X I) (i : I) : Twins d (spinZ (d.l i)) (-spinZ (d.r i)) := by
  refine ⟨spinZ i,d.act_zl i,?_⟩
  intro v
  have hn (w) : d.pack (-w) = -d.pack w := rfl
  rw [neg_mulVec,hn,d.act_zr i,conjTranspose_neg,Matrix.mul_neg,neg_neg]

theorem inside (d : Cut X I) {i j : I} (hne : i ≠ j) (t K : ℝ) :
    Twins d (piece t K (2*K) (d.l i) (d.l j)) (piece t K (2*K) (d.r i) (d.r j)) := by
  have h₁ : Twins d (hop (d.l i) (d.l j)) (hop (d.r j) (d.r i)) :=
    ⟨_,d.act_hl i j,d.act_hr hne.symm⟩
  have h₂ : Twins d (hop (d.l j) (d.l i)) (hop (d.r i) (d.r j)) :=
    ⟨_,d.act_hl j i,d.act_hr hne⟩
  have h₃ := (twin_z d i).mul (twin_z d j)
  rw [neg_mul_neg] at h₃
  rw [center,center,add_comm (hop (d.r i) (d.r j))]
  simpa only [map_neg,Complex.conj_ofReal] using
    ((((h₁.add h₂).smul (-(t:ℂ))).add (h₃.smul (K:ℂ))).add
      ((Twins.one d).smul ((-K/4:ℝ):ℂ)))

theorem spanning (d : Cut X I) (i : I) (ht : 0 ≤ t) (hk : 0 ≤ K) :
    Good d (piece t K (2*K) (d.l i) (d.r i)) := by
  have h₁ : Good d (-hop (d.l i) (d.r i)) := Good.cross (Twins.bits d i true)
  have h₂ : Good d (-hop (d.r i) (d.l i)) := by
    rw [hop,ladder_commute (d.dis i i).symm]
    exact Good.cross (Twins.bits d i false)
  have h₃ := Good.cross (twin_z d i)
  rw [Matrix.mul_neg,neg_neg] at h₃
  rw [center,neg_smul,← smul_neg,neg_add]
  exact (((h₁.add h₂).scale ht).add (h₃.scale hk)).add (Good.scalar d _)

end XY.Square.Poles
