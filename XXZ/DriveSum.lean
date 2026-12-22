module

public import XXZ.DriveTriangle

/-!
# The sum of all chords in a square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

variable {J : Type} [Fintype J]

theorem val_sum (v : Wave X) (D : J → Op X) :
    Pulse.val v (∑ i, D i) = ∑ i, Pulse.val v (D i) := by
  simp only [Pulse.val,ev_sum,Complex.re_sum]

theorem cross_sum (v : Wave X) (A B : J → Op X) :
    ∑ i, ∑ j, Pulse.val v (A i * B j) = Pulse.val v ((∑ i, A i) * ∑ j, B j) := by
  simp only [sum_mul,mul_sum,val_sum]
  exact sum_comm

theorem sum_chords (v : Wave X) (x : J → X) :
    ∑ i, ∑ j, chord (x i) (x j) v =
      4 * (Fintype.card J:ℝ)^2 * mass v - 2 * size (collective x false) v := by
  let A := fun i => ladder (x i) false
  have e₁ : ∑ i, ∑ j, Pulse.val v ((A j)ᴴ*A i) = ∑ i, ∑ j, Pulse.val v ((A i)ᴴ*A j) := sum_comm
  have e₂ : ∑ i, ∑ j, Pulse.val v (A j*(A i)ᴴ) = ∑ i, ∑ j, Pulse.val v (A i*(A j)ᴴ) := sum_comm
  simp only [chord,size_quad,quad_diff,quad_site,Pulse.val_sub,Pulse.val_add,Pulse.val_one,
    ← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold A at e₁ e₂
  rw [e₁,e₂,cross_sum,cross_sum]
  simp only [quad,collective,conjTranspose_sum,Pulse.val_add]
  ring

theorem size_scale (a : ℝ) (v : Wave X) (A : Op X) :
    size ((a:ℂ) • A) v = a^2*size A v := by
  rw [size_eq,size_eq,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mulVec,smul_mulVec,mass_smul,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem square_chords (R : ℕ) (v : Wave (Site L)) :
    (∑ x : Site R, ∑ y : Site R, ((volume R)⁻¹^2 / 2) *
        chord (windowMap L R x) (windowMap L R y) v) + (-2)*mass v = -size (wide L R false) v := by
  simp only [← mul_sum,sum_chords,wide,size_scale,windowMap]
  rw [show (Fintype.card (Site R):ℝ) = volume R from rfl]
  have := volume_pos R
  field_simp
  ring

end XY.Square.Drive
