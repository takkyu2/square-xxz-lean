module

public import XXZ.ShearMoment
public import XXZ.SwapRare

/-!
# Insertion ratios increase upon removing a particle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X} {σ : Config X} {i j : X}

theorem det_nonneg {c d : ℝ} (hb : 0 < b)
    (hp : ∀ z : ℂ, 0 < z.im → a + Complex.I * c + z * (b + Complex.I * d) ≠ 0) :
    a*d ≤ b*c := by
  by_contra! h
  let u := (a:ℂ) + Complex.I * c
  let v := (b:ℂ) + Complex.I * d
  have hv : v ≠ 0 := by
    have he : v.re = b := by simp [v]
    intro h
    rw [h,Complex.zero_re] at he
    exact hb.ne he
  have hz : 0 < (-u/v).im := by
    rw [Complex.div_im,← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hv)
    simp [u,v]
    linarith only [h]
  exact hp _ hz (by change u + -u/v * v = 0; rw [div_mul_cancel₀ _ hv,add_neg_cancel])

theorem det (hu : Upper.Law (modulus u)) (hp : ∀ σ, u σ ≠ 0)
    (hi : σ i = false) (hj : σ j = false) (he : i ≠ j) :
    ‖u σ‖ * ‖u (Function.update (Function.update σ i true) j true)‖ ≤
      ‖u (Function.update σ i true)‖ * ‖u (Function.update σ j true)‖ := by
  have ht (l : X) : Upper.Line 1 (fun y => 1 + y • ladder l false) := by
    simpa [signed] using! ladder_line l false zero_le_one
  apply det_nonneg (norm_pos_iff.mpr (hp _))
  intro z hz
  have hf := (ht i).right ((ht j).good Complex.I (by simp))
  have hb := row_bound hu σ (by simp [modulus,hp]) hf 0 hz
  have hr (w : ℂ) :
      (((1+w • ladder i false)*(1+Complex.I • ladder j false)) *ᵥ modulus u) σ =
      (‖u σ‖:ℂ) + Complex.I * ‖u (Function.update σ j true)‖ +
      w * (‖u (Function.update σ i true)‖ +
        Complex.I * ‖u (Function.update (Function.update σ i true) j true)‖) := by
    simp only [← mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ladder_apply,hi,hj,
      Function.update_of_ne he.symm,↓reduceIte,modulus,Bool.not_false]
  rw [hr,hr] at hb
  intro heq
  rw [heq,norm_zero,mul_zero,zero_mul,add_zero] at hb
  have hx := congrArg Complex.re (norm_le_zero_iff.mp hb)
  simp [hp] at hx

def insertRatio (u : Wave X) (σ : Config X) (i : X) : ℝ :=
  ‖(ladder i false *ᵥ u) σ‖ / ‖u σ‖

theorem insert_mono (hu : Upper.Law (modulus u)) (hp : ∀ σ, u σ ≠ 0)
    {i : X} (hi : σ i = false) (j : X) :
    insertRatio u (Function.update σ i true) j ≤ insertRatio u σ j := by
  unfold insertRatio
  rw [ladder_apply,ladder_apply]
  by_cases he : i = j
  · subst i
    simp
    positivity
  rw [Function.update_of_ne (Ne.symm he)]
  cases hj : σ j
  · simp only [↓reduceIte,Bool.not_false]
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (hp _)) (norm_pos_iff.mpr (hp _)),mul_comm,
      mul_comm _ ‖u (Function.update σ i true)‖]
    exact det hu hp hi hj he
  simp

end XY.Square.Shear
