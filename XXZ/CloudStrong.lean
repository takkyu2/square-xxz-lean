module

public import XXZ.CloudPolar

/-!
# A uniform weak-to-strong estimate on the bottom band
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}

theorem cross_bound (hv : mass v ≤ 1) (hw : mass w ≤ s^2) (hs : 0 ≤ s)
    (ha : ‖A‖ ≤ 4) : (br (A *ᵥ v) w).re ≤ 4*s := by
  refine (Complex.re_le_norm _).trans ((Time.bound ..).trans ?_)
  have h₁ := Real.sqrt_le_sqrt (matrix_le hv ha)
  have h₂ := Real.sqrt_le_sqrt hw
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] at h₁
  rw [Real.sqrt_sq hs] at h₂
  exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by norm_num)

theorem adj_le (ha : ‖A‖ ≤ C) : ‖Aᴴ‖ ≤ C := by
  rw [← star_eq_conjTranspose,norm_star]
  exact ha

theorem cheap_map (hv : mass u ≤ 1) (hs : 0 ≤ s) (hw : mass (free p L *ᵥ u) ≤ s^2)
    (ha : ‖P‖ ≤ 2) (hd : ‖adOp Pᴴ (adOp P (free p L))‖ ≤ s) :
    Faint.cost p (P *ᵥ u) ≤ 9*s := by
  have h₁ : ‖Pᴴ‖ ≤ 2 := adj_le ha
  have h₂ := (norm_mul_le Pᴴ P).trans (mul_le_mul h₁ ha (norm_nonneg _) (by norm_num))
  have h₃ := (norm_mul_le P Pᴴ).trans (mul_le_mul ha h₁ (norm_nonneg _) (by norm_num))
  norm_num at h₂ h₃
  have h := Faint.correcting _ P u (free_h p L)
  apply (le_add_of_nonneg_right (cost_nn p (Pᴴ *ᵥ u))).trans (h.trans ?_)
  linarith only [cross_bound hv hw hs h₂,cross_bound hv hw hs h₃,
    mul_le_mul hd hv (mass_nonneg _) hs]

theorem smoothed (hu : mass u = 1) (hs : 0 < s) (hc : Faint.cost p u ≤ s^2) :
    ∃ v, mass v ≤ 1 ∧ mass (v-u) ≤ 2*s ∧ Faint.cost p v ≤ s ∧ mass (free p L *ᵥ v) ≤ s^2 := by
  have hi := inv_pos.mpr hs
  refine ⟨cold p L s⁻¹ *ᵥ u,(mass_short _ (cold_norm _ _ hi.le)).trans_eq hu,
    (cold_loss _ _ hi.le).trans ?_,(cold_energy _ _ hi).trans_eq ?_,?_⟩
  · rw [survives]
    have ht := cold_lower p u (s⁻¹+s⁻¹)
    have hh := mul_le_mul_of_nonneg_left hc (add_nonneg hi.le hi.le)
    have hx : (s⁻¹+s⁻¹)*s^2 = 2*s := by field_simp; ring
    linarith only [ht,hh,hx]
  · rw [hu,mul_one,one_div,inv_inv]
  rw [mulVec_mulVec]
  exact matrix_le hu.le (by simpa using free_norm p L hi)

theorem Tests.shrinks (h : Tests p P s ε) (hs : 0 < s) (he : s ≤ ε) (hu : s ≤ 1)
    (ha : ‖P‖ ≤ 2) (hd : ‖adOp Pᴴ (adOp P (free p L))‖ ≤ s^2) :
    Shrinks p P (s^4) (100*ε) := by
  intro u hm hc
  rw [show s^4 = (s^2)^2 by ring] at hc
  obtain ⟨v,hv,hdiff,h₁,h₂⟩ := smoothed hm (pow_pos hs 2) hc
  have h₃ := h.pair hs (hs.le.trans he) ha v (P *ᵥ v)
  rw [br_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)] at h₃
  have h₄ := cheap_map hv (sq_nonneg _) h₂ ha hd
  have h₅ : mass (P *ᵥ v) ≤ ε*(1+2^2) + 3*(s^2+9*s^2)/s :=
    h₃.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hv (matrix_le hv ha))
      (hs.le.trans he)) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h₁ h₄) (by norm_num)) hs.le))
  rw [show 3*(s^2+9*s^2)/s = 30*s by field_simp; ring] at h₅
  have h₆ := (Pulse.mass_bound (v-u) P).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) hdiff (mass_nonneg _) (sq_nonneg _))
  rw [mulVec_sub] at h₆
  have h₇ := mass_sub_le (P *ᵥ v) (P *ᵥ v-P *ᵥ u)
  rw [sub_sub_cancel] at h₇
  linarith only [h₅,h₆,h₇,he,hs,pow_le_of_le_one hs.le hu (show (2:ℕ) ≠ 0 by decide)]

end XY.Square.Cloud
