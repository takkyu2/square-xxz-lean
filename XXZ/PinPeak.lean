module

public import XXZ.PinProbe

/-!
# The top of the finite spectrum and tilted trace comparisons
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def peak (A : Op X) := Real.log ‖exp A‖

theorem peak_spec (ha : A.IsHermitian) :
    (∀ v, mass v = 1 → (ev v A).re ≤ peak A) ∧
    ∃ v, mass v = 1 ∧ (ev v A).re = peak A := by
  obtain ⟨i,hi⟩ := select_value ha
  have he : ∃ v, mass v = 1 ∧ (ev v A).re = ha.eigenvalues i :=
    ⟨mode ha i,mode_unit ha i,mode_energy ha i⟩
  rw [peak,exp_log_norm ha hi he]
  exact ⟨hi,he⟩

theorem peak_le (ha : A.IsHermitian)
    (h : ∀ v, mass v = 1 → (ev v A).re ≤ C) : peak A ≤ C := by
  obtain ⟨v,hv,he⟩ := (peak_spec ha).2
  exact he.ge.trans (h _ hv)

omit [Fintype X] in
theorem herm_scaled (ha : A.IsHermitian) (s : ℝ) : ((s:ℂ) • A).IsHermitian := by
  simp only [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,ha.eq]

theorem peak_scaled (ha : A.IsHermitian) (hs : 0 ≤ s) : peak ((s:ℂ) • A) = s * peak A := by
  obtain ⟨v,hv,he⟩ := (peak_spec ha).2
  apply exp_log_norm (herm_scaled ha s)
  · intro ψ hψ
    rw [ev_smul,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ((peak_spec ha).1 _ hψ) hs
  exact ⟨v,hv,by rw [ev_smul,Complex.re_ofReal_mul,he]⟩

theorem exp_peak (A : Op X) : Real.exp (peak A) = ‖exp A‖ :=
  Real.exp_log (norm_pos_iff.mpr (Matrix.isUnit_exp _).ne_zero)

theorem Meter.upper (h : Meter φ C) (A : Op X) :
    ‖φ (exp A)‖ ≤ Real.exp (peak A + C) := by
  rw [Real.exp_add,exp_peak,mul_comm]
  exact h.up _

theorem Meter.lower (h : Meter φ C) (ha : A.IsHermitian) :
    Real.exp (peak A - C) ≤ ‖φ (exp A)‖ := by
  rw [Real.exp_sub,exp_peak,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact h.low ha

end XY.Square.Pin
