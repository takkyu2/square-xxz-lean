module

public import XXZ.BandTransfer

/-!
# A two-sided Taylor remainder for generators unbounded below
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

theorem tangent (h : z ≤ 1/2) : |Real.exp z - 1 - z| ≤ 2*z^2 := by
  have hh := Real.add_one_le_exp z
  rw [abs_of_nonneg (by linarith)]
  have hp : 0 < 1-z := by linarith
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hu,mul_le_mul_of_nonneg_right h (sq_nonneg z)]

def remainder (s z : ℝ) := (Real.exp (s*z)-1-s*z)/z^2

theorem small (h : s*z ≤ 1/2) : |remainder s z| ≤ 2*s^2 := by
  by_cases hz : z = 0
  · subst z; simp [remainder]; positivity
  rw [remainder,abs_div,abs_of_pos (sq_pos_of_ne_zero hz),div_le_iff₀ (sq_pos_of_ne_zero hz),
    mul_assoc,← mul_pow]
  exact tangent h

theorem factor (s z : ℝ) : z*remainder s z*z = Real.exp (s*z)-1-s*z := by
  by_cases hz : z = 0
  · simp [hz]
  unfold remainder
  field_simp

theorem expand (h : H.IsHermitian) (hs : ∀ i, s*h.eigenvalues i ≤ 1/2) :
    ∃ T : Op X, ‖T‖ ≤ 2*s^2 ∧ exp (s • H) - 1 - s • H = H*T*H := by
  refine ⟨resolve h fun i => ↑(remainder s (h.eigenvalues i)),?_,?_⟩
  · rw [Ray.norm_resolve,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact small (hs _)
  rw [← Complex.coe_smul,resolve_exp h]
  conv_lhs => rhs; arg 2; rw [← resolve_eq h]
  conv_rhs => lhs; lhs; rw [← resolve_eq h]
  conv_rhs => rhs; rw [← resolve_eq h]
  rw [← resolve_one h,resolve_smul,resolve_sub,resolve_sub,resolve_mul,resolve_mul]
  congr 1
  funext i
  simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one] using congrArg Complex.ofReal (factor s (h.eigenvalues i)).symm

theorem short_exp (h : H.IsHermitian) (ha : A.IsHermitian) (hs : ∀ i, s*h.eigenvalues i ≤ 1/2)
    (hb : ‖H*A‖ ≤ b) :
    ‖A*exp (s • H)*A - A^2 - s • (A*H*A)‖ ≤ 2*b^2*s^2 := by
  obtain ⟨T,ht,he⟩ := expand h hs
  have hh : A*exp (s • H)*A - A^2 - s • (A*H*A) = (H*A)ᴴ*T*(H*A) := by
    calc
      _ = A * (exp (s • H)-1-s • H) * A := by
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
          mul_one,sq,Matrix.mul_assoc]
      _ = _ := by simp only [he,conjTranspose_mul,ha.eq,h.eq,mul_assoc]
  rw [hh]
  have hu : ‖(H*A)ᴴ‖ ≤ b := by rw [← star_eq_conjTranspose,norm_star]; exact hb
  exact (Kick.prod (Kick.prod hu ht) hb).trans_eq (by ring)

end XY.Square.Drive
