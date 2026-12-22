module

public import XXZ.RibbonTop

/-!
# A pair of transverse fields with opposite tilts inside the unit strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin
open Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}

theorem herm_x (i : X) : (pauliX i).IsHermitian := by
  rw [IsHermitian,pauliX,conjTranspose_add,ladder_adj,ladder_adj]
  simp [add_comm]

theorem ready_x (i : X) (hz : z ∈ Ribbon.band) : Ready (W i + z • pauliX i) := by
  intro s hs
  have ha := abs_lt.mp (show |z.im| < 1 from hz)
  have he : W i + z • pauliX i =
      (Complex.I + z) • ladder i false + (z - Complex.I) • ladder i true := by
    unfold W pauliX; module
  rw [he,smul_add,smul_smul,smul_smul,basis_add]
  apply Generates.add
  · apply destroy_gen
    rw [Complex.im_ofReal_mul,Complex.add_im,Complex.I_im]
    exact mul_nonneg hs (by linarith)
  apply create_gen
  rw [Complex.im_ofReal_mul,Complex.sub_im,Complex.I_im]
  exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith)

def pair (i j : X) := pauliX i - pauliX j

theorem joint (ha : A.IsHermitian) (hr : Ready A) (i j : X) :
    Lane Ribbon.band (A + (W i + W j)) (pair i j) := by
  refine ⟨ha.add ((W_h i).add (W_h j)),(herm_x i).sub (herm_x j),?_⟩
  intro z hz
  have hn : -z ∈ Ribbon.band := by simpa [Ribbon.band] using hz
  rw [beam,pair,show A + (W i + W j) + z • (pauliX i - pauliX j) =
    A + (W i + z • pauliX i + (W j + -z • pauliX j)) by module]
  exact hr.add ((ready_x _ hz).add (ready_x _ hn))

end XY.Square.Aim
