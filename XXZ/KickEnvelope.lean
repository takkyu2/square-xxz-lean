module

public import XXZ.KickPair

/-!
# No zeros and a real logarithmic norm envelope for finite pulse trains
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

def price (H A : Op X) (s x : ℝ) := Real.log (‖wind H A x‖^2)/s

theorem wind_pos (H : Op X) (ha : Stable A) (z : ℂ) : 0 < ‖wind H A z‖ :=
  norm_pos_iff.mpr ((Matrix.isUnit_exp _).mul ha.direct.unit).ne_zero

theorem wind_cont (H : Op X) (ha : Stable A) (s : ℝ) : Continuous (price H A s) := by
  have he : Continuous (exp : Op X → Op X) :=
    (show Differentiable ℂ (exp : Op X → Op X) from fun _ => (exp_analytic _).differentiableAt).continuous
  exact ((show Continuous (fun x : ℝ => ‖wind H A x‖^2) by unfold wind; fun_prop).log
    (fun x => (sq_pos_of_pos (wind_pos H ha x)).ne')).div_const _

theorem envelope (hh : Vertical H) (ha : Stable A) (hs : 0 < s) : Envelope (price H A s) := by
  refine finite_test ?_ ?_
  · intro R _
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=R)).bddAbove_image (wind_cont H ha s).continuousOn
    exact ⟨C,fun x hx hr => hC (Set.mem_image_of_mem _ ⟨hx.le,hr⟩)⟩
  intro R _ ε he S
  obtain ⟨φ,C,_,hn,hu,hl⟩ := detector X
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_ge_atTop (C/(s*ε))) |>.exists
  let n := 2^k
  have hn' : 0 < (n:ℝ) := by unfold n; positivity
  have hb : 0 < (n:ℝ)*s := by positivity
  have hc : C ≤ n*(s*ε) := by
    rw [div_le_iff₀ (by positivity)] at hk
    simpa [n] using hk
  let F := fun z => φ (gram H A z ^ n)
  have hF : Differentiable ℂ F := φ.differentiable.comp ((gram_diff H A).pow n)
  have hz (z) (h : z ∈ right) : F z ≠ 0 := hn _ (good_pow (gram_good hh ha h) n)
  obtain ⟨G,hd,hG⟩ := exponential_power hF.differentiableOn hz (↑n*s)⁻¹ 0
  refine ⟨G,hd,?_,?_⟩
  · intro z h _
    have h₁ := (hu _).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le (gram H A z) n).trans (pow_le_pow_left₀ (norm_nonneg _) (gram_norm hh.herm A z) n))
      (Real.exp_pos C).le)
    have hu' := Real.log_le_log (norm_pos_iff.mpr (hz _ h)) h₁
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (sq_pos_of_pos (wind_pos H ha _)).ne'),
      Real.log_exp,Real.log_pow] at hu'
    rw [hG _ h,Real.exp_le_exp,add_zero,inv_mul_le_iff₀ hb,price,mul_add,
      mul_assoc, mul_div_cancel₀ _ hs.ne']
    linarith only [hu',hc]
  intro x _ hx
  have h := real_mem hx
  have hp : (gram H A x).PosSemidef :=
    (real_gram hh.herm _ _) ▸ posSemidef_conjTranspose_mul_self _
  have h₁ := hl _ (hp.pow n)
  have h₂ : ‖gram H A x‖ = ‖wind H A x‖^2 := by
    rw [real_gram hh.herm,← star_eq_conjTranspose,CStarRing.norm_star_mul_self,sq]
  rw [norm_two_power hp.isHermitian k,h₂] at h₁
  change (‖wind H A x‖^2)^n ≤ Real.exp C * ‖F x‖ at h₁
  have hl' := Real.log_le_log (pow_pos (sq_pos_of_pos (wind_pos H ha _)) _) h₁
  rw [Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (hz _ h)),Real.log_exp,Real.log_pow] at hl'
  rw [hG _ h,Real.exp_le_exp,add_zero,le_inv_mul_iff₀ hb,price,mul_sub,mul_assoc,
    mul_div_cancel₀ _ hs.ne']
  linarith only [hl',hc]

end XY.Square.Kick
