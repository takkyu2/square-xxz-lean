module

public import XXZ.NearCone
public import XY.Kubo

/-!
# Complex spectral multipliers and the stationary ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso NormedSpace
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

variable {H : Op X} {u v : Wave X}

theorem paired (hH : H.IsHermitian) (f : Config X → ℂ) (u v : Wave X) :
    br u (resolve hH f *ᵥ v) =
      ∑ i, conj (br (mode hH i) u) * br (mode hH i) v * f i := by
  let U : Op X := hH.eigenvectorUnitary
  let T := diagonal f
  have hv (i : Config X) (w : Wave X) : (Uᴴ *ᵥ w) i = br (mode hH i) w := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,
      U,IsHermitian.eigenvectorUnitary_apply,br,mode]
  have he : br u (resolve hH f *ᵥ v) = br (Uᴴ *ᵥ u) (T *ᵥ (Uᴴ *ᵥ v)) := by
    change br u ((U*T*Uᴴ) *ᵥ v) = _
    rw [br_adj,conjTranspose_conjTranspose,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]
  rw [he,br]
  refine sum_congr rfl fun i _ => ?_
  rw [show (T *ᵥ (Uᴴ *ᵥ v)) i = f i * (Uᴴ *ᵥ v) i from mulVec_diagonal _ _ _,hv,hv]
  ring

theorem complex_spectrum (hH : H.IsHermitian) (z : ℂ) :
    exp (z • H) =
      resolve hH (fun i => Complex.exp (z * (hH.eigenvalues i:ℂ))) := by
  let U : Op X := hH.eigenvectorUnitary
  let d : Config X → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hu : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hH.eigenvectorUnitary.property.1
  have he : z • H = U * diagonal (z • d) * U⁻¹ := by
    rw [hu,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (z • ·) (resolve_eq hH).symm
  rw [he,Matrix.exp_conj _ _ (show IsUnit U from Unitary.isUnit_coe),hu,Matrix.exp_diagonal]
  have hd : exp (z • d) = fun i => Complex.exp (z * (hH.eigenvalues i:ℂ)) := by
    funext i
    rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.exp_eq_exp_ℂ]
  rw [hd]
  rfl

theorem fixed (hH : H.IsHermitian) (hz : H *ᵥ v = 0) (z : ℂ) :
    exp (z • H) *ᵥ v = v := by
  let U : Op X := hH.eigenvectorUnitary
  let d : Config X → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hl : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hr : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  have he : diagonal d *ᵥ (Uᴴ *ᵥ v) = 0 := by
    have ha := congrArg (Uᴴ.mulVec) hz
    rw [← resolve_eq hH] at ha
    change Uᴴ *ᵥ ((U * diagonal d * Uᴴ) *ᵥ v) = Uᴴ *ᵥ 0 at ha
    rw [mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul,mulVec_zero,
      ← mulVec_mulVec] at ha
    exact ha
  have hm : diagonal (fun i => Complex.exp (z * d i)) *ᵥ (Uᴴ *ᵥ v) = Uᴴ *ᵥ v := by
    funext i
    have ha := congrFun he i
    rw [mulVec_diagonal,Pi.zero_apply] at ha
    rw [mulVec_diagonal]
    rcases mul_eq_zero.mp ha with ha|ha <;> simp [ha]
  rw [complex_spectrum hH]
  change (U * diagonal (fun i => Complex.exp (z * d i)) * Uᴴ) *ᵥ v = v
  rw [← mulVec_mulVec,← mulVec_mulVec,hm,mulVec_mulVec,hr,one_mulVec]

end XY.Square.Near
