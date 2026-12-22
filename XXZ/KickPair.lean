module

public import XXZ.KickTest

/-!
# Half-plane field inserted at the end of an arbitrary stable period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}

structure Stable (A : Op X) : Prop where
  direct : Good A
  reverse : Good Aᴴ

structure Vertical (H : Op X) : Prop where
  herm : H.IsHermitian
  right : ∀ z : ℂ, 0 < z.re → Ready (z • H)

def wind (H A : Op X) (z : ℂ) := exp (z • H) * A

def gram (H A : Op X) (z : ℂ) := Aᴴ * exp ((z+z) • H) * A

theorem star_wind (hh : H.IsHermitian) (A : Op X) (z : ℂ) :
    (wind H A z)ᴴ = Aᴴ * exp (conj z • H) := by
  rw [wind,conjTranspose_mul,← Matrix.exp_conjTranspose,conjTranspose_smul,hh.eq,
    Complex.star_def]

theorem wind_mul (hh : H.IsHermitian) (A : Op X) (z w : ℂ) :
    (wind H A z)ᴴ * wind H A w = Aᴴ * exp ((conj z+w) • H) * A := by
  rw [star_wind hh,wind,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left (conj z)).smul_right w)]
  simp only [Matrix.mul_assoc]

theorem wind_norm (hh : H.IsHermitian) (A : Op X) (z : ℂ) :
    ‖wind H A z‖ = ‖wind H A z.re‖ := by
  apply (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp
  rw [← CStarRing.norm_star_mul_self,← CStarRing.norm_star_mul_self,
    star_eq_conjTranspose,star_eq_conjTranspose,wind_mul hh,wind_mul hh,
    Complex.conj_ofReal,add_comm (conj z),Complex.add_conj,two_mul,Complex.ofReal_add]

theorem real_gram (hh : H.IsHermitian) (A : Op X) (x : ℝ) :
    gram H A x = (wind H A x)ᴴ * wind H A x := by
  rw [wind_mul hh, Complex.conj_ofReal,gram]

theorem gram_norm (hh : H.IsHermitian) (A : Op X) (z : ℂ) :
    ‖gram H A z‖ ≤ ‖wind H A z.re‖^2 := by
  rw [show gram H A z = (wind H A (conj z))ᴴ * wind H A z by
    rw [wind_mul hh,starRingEnd_apply,Complex.star_def,starRingEnd_self_apply]; rfl]
  refine (norm_mul_le _ _).trans ?_
  rw [← star_eq_conjTranspose,norm_star,wind_norm hh _ z,wind_norm hh _ (conj z),Complex.conj_re,sq]

theorem gram_diff (H A : Op X) : Differentiable ℂ (gram H A) := by
  have hh : Differentiable ℂ (exp : Op X → Op X) := fun z => (exp_analytic _).differentiableAt
  unfold gram
  exact (differentiable_const _).mul (hh.comp
    (show Differentiable ℂ (fun z : ℂ => (z+z) • H) by fun_prop)) |>.mul (differentiable_const _)

theorem gram_good (hh : Vertical H) (ha : Stable A) {z : ℂ} (hz : z ∈ right) :
    Good (gram H A z) := by
  have h := (hh.right (z+z) (by rw [Complex.add_re]; exact add_pos hz hz)).good zero_le_one
  rw [one_smul] at h
  exact (ha.reverse.mul h).mul ha.direct

end XY.Square.Kick
