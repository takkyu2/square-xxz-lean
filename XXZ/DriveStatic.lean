module

public import XXZ.DriveRemainder

/-!
# Absolute generator control after compression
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

variable {A : Op (Site L)}

def tilt (p : Parameters) (C : ℝ) (A : Op (Site L)) := C • gen p L + A

theorem tilt_h (hp : Zone p.1 p.2.1) (C : ℝ) (ha : A.IsHermitian) :
    (tilt p C A).IsHermitian := by
  rw [tilt,← Complex.coe_smul]
  exact (herm_scaled (gen_base hp _).herm C).add ha

theorem tilt_high (hc : 0 ≤ C) (ha : ‖A‖ ≤ b) (hh : (tilt p C A).IsHermitian)
    (i : Config (Site L)) : hh.eigenvalues i ≤ b := by
  have he := mode_energy hh i
  have hu := mode_unit hh i
  have ht := Pulse.val_norm (mode hh i) A
  rw [hu,mul_one] at ht
  change Pulse.val (mode hh i) (C • gen p L + A) = _ at he
  rw [Pulse.val_add,Pulse.val_scale] at he
  unfold Pulse.val at he ht
  linarith only [he,ht,ha,mul_nonpos_of_nonneg_of_nonpos hc (gen_nonpos p hu)]

theorem idle_gen (p : Parameters) (L : ℕ) (hs : 0 < s) :
    ‖gen p L * cold p L (s^4)⁻¹‖ ≤ s^4 := by
  have he : gen p L = -free p L := by
    rw [gen,free,gap_zero_field,shifted,neg_sub,sub_eq_add_neg,add_comm]
  rw [he,neg_mul,norm_neg]
  simpa using free_norm p L (inv_pos.mpr (pow_pos hs 4))

theorem tilt_size (hc : 0 ≤ C) (ha : ‖A‖ ≤ b) (hs : 0 < s) (hu : s ≤ 1) :
    ‖tilt p C A * cold p L (s^4)⁻¹‖ ≤ C+b := by
  rw [tilt,add_mul,Matrix.smul_mul]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg hc]
  exact add_le_add (mul_le_of_le_one_right hc ((idle_gen p L hs).trans (pow_le_one₀ hs.le hu)))
    ((Kick.prod ha (cold_norm _ _ (by positivity))).trans_eq (mul_one _))

theorem wiped (hc : 0 ≤ C) (s : ℝ) (hs : 0 < s) (A : Op (Site L)) :
    let R := cold p L (s^4)⁻¹
    ‖R * tilt p C A * R - R * A * R‖ ≤ C*s^4 := by
  let R := cold p L (s^4)⁻¹
  have he : R * tilt p C A * R - R * A * R = C • (R * (gen p L * R)) := by
    simp [tilt,mul_assoc,mul_add,add_mul]
  dsimp only
  rw [he,norm_smul,Real.norm_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (Kick.prod (cold_norm p L (show 0 ≤ (s^4)⁻¹ by positivity))
    (idle_gen _ _ hs)).trans_eq (one_mul _)

end XY.Square.Drive
