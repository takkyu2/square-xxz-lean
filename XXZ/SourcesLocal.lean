module

public import XXZ.ResponseSupport
public import XXZ.AimPair

/-!
# Both stability cones for one complex transverse field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def localField (i : Site L) (x : ℝ) (z : ℂ) := (x:ℂ) • pauliX i + z • W i

def asymmetric (i : Site L) (x y : ℝ) := (x-y) • atom i false + (x+y) • atom i true

theorem embed_asymmetric (i : Site L) (x y : ℝ) :
    embed (asymmetric i x y) = localField i x ((y:ℂ)*Complex.I) := by
  simp only [asymmetric,localField,pauliX,W,map_add,embed_smul,embed_atom,
    Complex.ofReal_add,Complex.ofReal_sub,smul_smul,mul_assoc,Complex.I_mul_I]
  module

theorem asymmetric_size (i : Site L) (h : |y| ≤ x) : Size (asymmetric i x y) 1 (2*x) := by
  have hh := abs_le.mp h
  have h₁ := (size_atom i false).smul (sub_nonneg.mpr hh.2)
  have h₂ := (size_atom i true).smul (show 0 ≤ x+y by linarith)
  exact (h₁.add h₂).mono le_rfl (by linarith)

theorem rot_x (i : Site L) : rot (pauliX i) = W i := by
  simp [pauliX,rot_ladder,arm,signed,W,sub_eq_add_neg,smul_add]

theorem rot_w (i : Site L) : rot (W i) = -pauliX i := by
  simp [W,rot_smul,rot_ladder,arm,signed,pauliX,smul_add,smul_smul,add_comm]

theorem rot_ready (i : Site L) (hz : |z.im| ≤ x) : Pin.Ready (rot (localField i x z)) := by
  have hh : rot (localField i x z) =
      ((x:ℂ) * Complex.I - z) • ladder i false +
      (-(x:ℂ) * Complex.I - z) • ladder i true := by
    rw [localField,map_add,rot_smul,rot_smul,rot_x,rot_w,W,pauliX]
    module
  intro s hs
  rw [hh,smul_add,smul_smul,smul_smul,basis_add]
  apply Generates.add
  · apply destroy_gen
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hs (by simp; linarith [le_abs_self z.im])
  apply create_gen
  rw [Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hs (by simp; linarith [neg_le_abs z.im])

theorem source_ready (i : Site L) (x : ℝ) (hz : 0 ≤ z.re) : Pin.Ready (localField i x z) := by
  have hh : localField i x z = ((x:ℂ)+z*Complex.I) • ladder i false +
      ((x:ℂ)-z*Complex.I) • ladder i true := by
    unfold localField W pauliX
    module
  intro s hs
  rw [hh,smul_add,smul_smul,smul_smul,basis_add]
  apply Generates.add
  · apply destroy_gen
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hs (by simpa)
  apply create_gen
  rw [Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hs (by simpa)

theorem local_herm (i : Site L) (x y : ℝ) : (localField i x y).IsHermitian :=
  (herm_scaled (Aim.herm_x i) x).add (herm_scaled (W_h i) y)

end XY.Square.Sources
