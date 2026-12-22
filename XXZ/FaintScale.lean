module

public import XXZ.FaintPure

/-!
# Scaling and polarization of the angular bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem error_scale [DecidableEq X] (v : Wave X) (x y : X) (z : ℂ) :
    error (z • v) x y = ‖z‖^2 * error v x y := by
  rw [error,error,mul_sum]
  apply sum_congr rfl
  intro σ _
  generalize Diag.flip x y σ = τ
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.ofReal_mul]
  rw [show (‖z‖:ℂ)*‖v τ‖*(z*v σ) - (‖z‖:ℂ)*‖v σ‖*(z*v τ) =
    (‖z‖:ℂ)*z*((‖v τ‖:ℂ)*v σ - (‖v σ‖:ℂ)*v τ) by ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,sq]

theorem Soft.error_zero (h : Soft l α) (hu : ∀ᶠ i in F, 1 ≤ mass (α i)) (ht : 0 < p.1)
    (x y : Cell) : Tendsto (flat l α x y) F (𝓝 0) := by
  let z (i) : ℂ := ((Real.sqrt (mass (α i)))⁻¹ : ℝ)
  have hz (i) : ‖z i‖^2 = (mass (α i))⁻¹ := by
    simp [z,Real.sqrt_nonneg,abs_of_nonneg,inv_pow,Real.sq_sqrt (mass_nonneg _)]
  have hv : ∀ᶠ i in F, mass (z i • α i) = 1 := by
    filter_upwards [hu] with i hi
    rw [mass_smul,hz,inv_mul_cancel₀ (zero_lt_one.trans_le hi).ne']
  have he : Soft l (fun i => z i • α i) := by
    refine ⟨⟨1,hv.mono fun _ hi => hi.le⟩,squeeze_zero'
      (Eventually.of_forall fun _ => cost_nn ..) ?_ h.zero⟩
    filter_upwards [hu] with i hi
    rw [cost_scale,hz]
    exact mul_le_of_le_one_left (cost_nn ..) (inv_le_one_of_one_le₀ hi)
  obtain ⟨a,ha⟩ := h.size
  have hf := (he.unit_error hv ht x y).const_mul a
  rw [mul_zero] at hf
  refine squeeze_zero' (Eventually.of_forall fun _ => error_nn ..) ?_ hf
  filter_upwards [hu,ha] with i hi hj
  dsimp only [flat]
  rw [error_scale,hz,← mul_assoc,← div_eq_mul_inv]
  exact le_mul_of_one_le_left (error_nn ..)
    ((one_le_div (zero_lt_one.trans_le hi)).mpr hj)

end XY.Square.Faint
