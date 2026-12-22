module

public import XXZ.KickEnvelope
public import XXZ.FaintTiny
public import XXZ.NearPhase

/-!
# Positive imaginary-time contraction at absolute excess zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}

theorem val_abs (v : Wave X) (A : Op X) : |Pulse.val v A| ≤ ‖A‖ * mass v := by
  have h := val_norm v (-A)
  rw [norm_neg,← neg_one_smul ℝ A,val_scale,neg_one_mul] at h
  exact abs_le.mpr ⟨neg_le.mp h,val_norm v A⟩

theorem max_norm (A : Op X) : ∃ v, mass v = 1 ∧ mass (A *ᵥ v) = ‖A‖^2 := by
  have h := posSemidef_conjTranspose_mul_self A
  obtain ⟨i,hi⟩ := select_value h.isHermitian
  refine ⟨_,mode_unit h.isHermitian i,?_⟩
  rw [← val_square,Pulse.val,mode_energy,sq,← l2_opNorm_conjTranspose_mul_self]
  apply le_antisymm
  · simpa only [Pulse.val,mode_energy,mode_unit,mul_one] using
      val_norm (mode h.isHermitian i) (Aᴴ * A)
  conv_lhs => rw [← resolve_eq h.isHermitian,norm_resolve]
  rw [pi_norm_le_iff_of_nonneg (h.eigenvalues_nonneg _)]
  intro j
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg _)]
  exact (mode_energy h.isHermitian _).symm.le.trans (hi _ (mode_unit _ _))

theorem Stable.mul (h : Stable A) (g : Stable B) : Stable (A*B) :=
  ⟨h.direct.mul g.direct,by rw [conjTranspose_mul]; exact g.reverse.mul h.reverse⟩

theorem stable_exp (ha : A.IsHermitian) (hh : Ready A) (hs : 0 ≤ s) : Stable (exp (s • A)) := by
  refine ⟨hh.good hs,?_⟩
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,ha.eq,star_trivial]
  exact hh.good hs

def cold (p : Parameters) (L : ℕ) (s : ℝ) := exp ((↑(-s):ℂ) • free p L)

theorem cold_eq (p : Parameters) (L : ℕ) (s : ℝ) : cold p L s = exp (s • gen p L) := by
  rw [cold,Complex.ofReal_neg,neg_smul,← Complex.coe_smul,← smul_neg]
  congr 2
  rw [free,gap_zero_field,shifted,gen,neg_sub,sub_eq_add_neg,add_comm]

theorem cold_stable (hp : Zone p.1 p.2.1) (L : ℕ) (hs : 0 ≤ s) : Stable (cold p L s) := by
  rw [cold_eq]
  exact stable_exp (gen_base hp _).herm (gen_base hp _).ready hs

theorem cold_h (p : Parameters) (L : ℕ) (s : ℝ) : (cold p L s).IsHermitian := by
  rw [cold,resolve_exp (free_h p L)]
  exact resolve_real ..

theorem cold_add (p : Parameters) (L : ℕ) (s t : ℝ) :
    cold p L s * cold p L t = cold p L (s+t) := by
  rw [cold,cold,cold,← Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _),← add_smul,neg_add,Complex.ofReal_add]

theorem cold_pow (p : Parameters) (L : ℕ) (s : ℝ) (n : ℕ) :
    (cold p L s)^n = cold p L (n*s) := by
  induction n with
  | zero => simp [cold]
  | succ n ih => rw [pow_succ,ih,cold_add,Nat.cast_succ,add_mul,one_mul]

theorem low_nn (p : Parameters) (L : ℕ) (i : Config (Site L)) :
    0 ≤ (free_h p L).eigenvalues i := by
  rw [← mode_energy]
  exact cost_nn ..

theorem cold_norm (p : Parameters) (L : ℕ) (hs : 0 ≤ s) : ‖cold p L s‖ ≤ 1 := by
  rw [cold,resolve_exp (free_h p L),norm_resolve,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (low_nn ..)

end XY.Square.Kick
