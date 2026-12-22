module

public import XXZ.CloudSample

/-!
# Local energy costs of a directed transfer between samples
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

def level (p : Parameters) := magnetization p ^ 2 / 4

theorem level_nn (p : Parameters) : 0 ≤ level p := by unfold level; positivity

theorem level_le (p : Parameters) : level p ≤ 1 := by
  obtain ⟨ω,hω,he,-⟩ := M_attained p.1 p.2.1 p.2.2
  have hh : |(amplitude ω).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hω.1.1.1.bound _)
  rw [level,magnetization,← he,transverse_eq hω.1.1.1]
  nlinarith only [sq_le_sq.mpr (show |(amplitude ω).re| ≤ |1| by simpa using hh)]

def defect (a : ℝ) (A B : Op X) := (a:ℂ) • 1 - Aᴴ * B

theorem defect_le (ha : 0 ≤ a) (hh : a ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖defect a A B‖ ≤ 2 := by
  unfold defect
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (add_le_add hh ((norm_mul_le ..).trans (mul_le_mul (adj_le hA) hB (norm_nonneg _)
    zero_le_one))).trans (by norm_num)

theorem defect_double (a : ℝ) (A B H : Op X) :
    adOp (defect a A B)ᴴ (adOp (defect a A B) H) =
      adOp (Bᴴ*A) (adOp (Aᴴ*B) H) := by
  rw [defect,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,sub_ad,sub_ad,smul_ad,smul_ad]
  simp only [adOp,one_mul,mul_one,sub_self,smul_zero,zero_sub,mul_neg,neg_mul]
  abel

theorem derivative_product (hf : Function.Injective f₁) (g : Y → Site L) (j : Z → Site L)
    (t K μ : ℝ) (hh : |h| ≤ 1) (d b e : Bool) :
    ‖adOp (sample f₁ d) (adOp (sample g b * sample j e) (fieldOp t K μ h L))‖ ≤
      96*magnitude t K μ / pop J := by
  rw [product_ad,ad_linear,ad_product,ad_product]
  have ha := sample_second hf g t K μ hh d b
  have hb := sample_second hf j t K μ hh d e
  have hc := sample_comm hf g d b
  have hd := sample_comm hf j d e
  have h₁ := (norm_mul_le _ (sample j e)).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (sample_le j e)).trans ha)
  have h₂ := (norm_mul_le ..).trans (mul_le_mul (sample_first g t K μ hh b) hd
    (norm_nonneg _) ((norm_nonneg _).trans (sample_first g t K μ hh b)))
  have h₃ := (norm_mul_le ..).trans (mul_le_mul hc (sample_first j t K μ hh e)
    (norm_nonneg _) ((norm_nonneg _).trans hc))
  have h₄ := (norm_mul_le (sample g b) _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (sample_le g b)).trans hb)
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂))
    ((norm_add_le ..).trans (add_le_add h₃ h₄))).trans_eq (by ring))

theorem defect_cost (hf : Function.Injective f₁) (hg : Function.Injective f₂)
    (t K μ a : ℝ) (hh : |h| ≤ 1) :
    let P := defect a (sample f₁ false) (sample f₂ false)
    ‖adOp Pᴴ (adOp P (fieldOp t K μ h L))‖ ≤
      96*magnitude t K μ / pop Y + 96*magnitude t K μ / pop J := by
  dsimp only
  rw [defect_double,sample_adj,sample_adj,product_ad]
  refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (sample_le ..)).trans ?_))
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (sample_le ..)).trans ?_)))
  · exact derivative_product hg _ _ _ _ _ hh _ _ _
  exact derivative_product hf _ _ _ _ _ hh _ _ _

end XY.Square.Cloud
