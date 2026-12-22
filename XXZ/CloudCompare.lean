module

public import XXZ.CloudDefect

/-!
# Comparing arbitrary samples with the full window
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
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}

def fee (p : Parameters) := 192 * magnitude p.1 p.2.1 p.2.2

theorem fee_pos (p : Parameters) : 0 < fee p :=
  mul_pos (by norm_num) (XY.Square.Near.positive ..)

theorem diff_cost (hf : Function.Injective f₁) (hg : Function.Injective f₂)
    (h₁ : fee p / pop J ≤ a) (h₂ : fee p / pop Y ≤ a) :
    let P := sample f₁ false - sample f₂ false
    ‖adOp Pᴴ (adOp P (free p L))‖ ≤ a := by
  have hh : |(0:ℝ)| ≤ 1 := by norm_num
  have h₃ := sample_second hf f₁ p.1 p.2.1 p.2.2 hh true false
  have h₄ := sample_second hf f₂ p.1 p.2.1 p.2.2 hh true false
  have h₅ := sample_second hg f₁ p.1 p.2.1 p.2.2 hh true false
  have h₆ := sample_second hg f₂ p.1 p.2.1 p.2.2 hh true false
  dsimp only
  rw [free_delta,conjTranspose_sub,sample_adj,sample_adj,sub_ad,sub_ad,ad_sub,ad_sub]
  apply (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add h₃ h₄))
    ((norm_sub_le ..).trans (add_le_add h₅ h₆))).trans ?_)
  have hh' := (div_nonneg (fee_pos p).le (pop_pos J).le).trans h₁
  simp only [fee,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,hh']

theorem close_inner (hv : mass v = 1) (hB : ‖B‖ ≤ 1) (hc : ‖T‖ ≤ 1)
    (hs : 0 < ε) (ha : mass ((A-T) *ᵥ v) ≤ ε^2) (hb : mass ((B-T) *ᵥ v) ≤ ε^2) :
    ‖ev v (Aᴴ * B) - (mass (T *ᵥ v):ℂ)‖ ≤ 2*ε := by
  have h₁ := (Time.bound ((A-T) *ᵥ v) (B *ᵥ v)).trans (mul_le_mul
    (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt (matrix_le hv.le hB))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := (Time.bound (T *ᵥ v) ((B-T) *ᵥ v)).trans (mul_le_mul
    (Real.sqrt_le_sqrt (matrix_le hv.le hc)) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq hs.le,Real.sqrt_sq zero_le_one,mul_one,sub_mulVec,sub_br] at h₁
  rw [Real.sqrt_sq hs.le,Real.sqrt_sq zero_le_one,one_mul,sub_mulVec,br_sub,br_self] at h₂
  rw [← br_mul,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h₁ h₂)

theorem transfer_test (hm : 0 < ε) (ht : ‖T‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hu : mass v = 1) (hv : |mass (T *ᵥ v)-a| ≤ ε)
    (h₁ : mass ((A-T) *ᵥ v) ≤ ε^2) (h₂ : mass ((B-T) *ᵥ v) ≤ ε^2) :
    ‖ev v (defect a A B)‖ ≤ 3*ε := by
  rw [defect,ev_sub,ev_smul,ev_one,hu,Complex.ofReal_one,mul_one,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mass (T *ᵥ v):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (close_inner hu hb ht hm h₁ h₂) hv).trans_eq (by ring)

end XY.Square.Cloud
