module

public import XXZ.TowerRatio
public import XXZ.TowerWide

/-!
# Positivity in the occupation basis for collective lowering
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

def Positive (A : Op X) := ∀ v : Wave X, 0 ≤ v → 0 ≤ A *ᵥ v

theorem wide_pos (L R : ℕ) : Positive (wide L R false) := by
  intro v hv σ
  simp only [wide,collective,smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Pi.zero_apply]
  apply mul_nonneg (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (volume_pos R).le,rfl⟩)
  apply sum_nonneg
  intro i _
  rw [ladder_apply]
  split
  · exact hv _
  exact le_rfl

theorem Positive.power (ha : Positive A) (n : ℕ) : Positive (A^n) := by
  induction n with
  | zero => intro v hv; simpa
  | succ n ih =>
    intro v hv
    rw [pow_succ',← mulVec_mulVec]
    exact ha _ (ih _ hv)

theorem Positive.mono (ha : Positive A) (hv : v ≤ w) : A *ᵥ v ≤ A *ᵥ w := by
  have hh := ha _ (sub_nonneg.mpr hv)
  rwa [mulVec_sub,sub_nonneg] at hh

theorem inner_mono (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ (br v w).re := by
  have he : 0 ≤ br v w :=
    sum_nonneg fun σ _ => mul_nonneg (by simpa [Complex.nonneg_iff,eq_comm] using (show 0 ≤ v σ from hv σ)) (hw σ)
  exact (Complex.nonneg_iff.mp he).1

theorem mass_mono (hv : 0 ≤ v) (hle : v ≤ w) : mass v ≤ mass w := by
  have hu := inner_mono hv (sub_nonneg.mpr hle)
  have hz := inner_mono (hv.trans hle) (sub_nonneg.mpr hle)
  rw [br_sub,Complex.sub_re,br_self,Complex.ofReal_re] at hu hz
  rw [br_re_flip w v] at hz
  linarith

omit [Fintype X] in
theorem scaled_mono (hc : 0 ≤ c) (hv : v ≤ w) :
    (c:ℂ) • v ≤ (c:ℂ) • w :=
  fun σ => mul_le_mul_of_nonneg_left (hv σ) (Complex.nonneg_iff.mpr ⟨hc,rfl⟩)

theorem geom_succ (A : Op X) (v : Wave X) (c : ℝ) (n : ℕ) :
    geom A c (n+1) *ᵥ v = v + (c:ℂ) • (A *ᵥ (geom A c n *ᵥ v)) := by
  rw [geom,add_mulVec,one_mulVec,smul_mulVec,mulVec_mulVec]

end XY.Square.Tower
