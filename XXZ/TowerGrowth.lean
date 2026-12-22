module

public import XXZ.TowerOrthant

/-!
# Lower bounds via the final power of a positive geometric polynomial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

theorem geom_inc (ha : Positive A) (hc : 0 ≤ c) (hv : 0 ≤ v) (n : ℕ) :
    geom A c n *ᵥ v ≤ geom A c (n+1) *ᵥ v := by
  induction n with
  | zero =>
    rw [geom_succ,geom,one_mulVec]
    exact le_add_of_nonneg_right (by simpa using scaled_mono hc (ha _ hv))
  | succ n ih =>
    rw [geom_succ A v c (n+1),geom_succ]
    rw [geom_succ] at ih
    exact add_le_add le_rfl (scaled_mono hc (ha.mono ih))

theorem geom_last (ha : Positive A) (hc : 0 ≤ c) (hv : 0 ≤ v) (n : ℕ) :
    (c:ℂ)^n • ((A^n) *ᵥ v) ≤ geom A c n *ᵥ v := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ]
    apply le_trans _ (le_add_of_nonneg_left hv)
    have he := scaled_mono hc (ha.mono ih)
    rwa [mulVec_smul,smul_smul,← pow_succ',mulVec_mulVec,← pow_succ'] at he

theorem geom_pos (ha : Positive A) (hc : 0 ≤ c) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ geom A c n *ᵥ v := by
  induction n with
  | zero => simpa [geom]
  | succ n ih => exact ih.trans (geom_inc ha hc hv _)

theorem growth (ha : Positive A) (hc : 0 ≤ c) (hv : 0 ≤ v) (n : ℕ) :
    (c^2)^n * mass ((A^n) *ᵥ v) ≤ mass (geom A c n *ᵥ v) := by
  have hl : 0 ≤ (c:ℂ)^n • ((A^n) *ᵥ v) := by
    rw [← Complex.ofReal_pow]
    simpa using scaled_mono (pow_nonneg hc n) (ha.power n v hv)
  have he := mass_mono hl (geom_last ha hc hv n)
  rwa [mass_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    ← pow_mul,mul_comm n, pow_mul] at he

end XY.Square.Tower
