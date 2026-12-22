module

public import XXZ.HeightPair

/-!
# Fourth coefficient after centering the weighted first variation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {x y i j : Y} {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

omit [Fintype Y] in
theorem real_eq (hz : 0 ≤ u) (σ : Config Y) : ((u σ).re:ℂ) = u σ :=
  Complex.ext rfl (Complex.nonneg_iff.mp (hz σ)).2

theorem high (hu : Upper.Law u) (hv : 0 ≤ u) (hp : 0 < (u σ).re)
    (hU : 0 ≤ U *ᵥ u) (hV : 0 ≤ V *ᵥ u) (hW : 0 ≤ W *ᵥ u) (hT : 0 ≤ T *ᵥ u)
    (ha : a = ((V *ᵥ u) σ).re) (hb : b = ((U *ᵥ u) σ).re) (h₁ : 0 < a) (h₂ : 0 < b)
    (hJ : Jet M (2+2) ((-a:ℂ) • U+(b:ℂ) • V)
      ((a:ℂ)^2 • W-((a:ℂ)*b) • (U*V)+(b:ℂ)^2 • T)
      (((a:ℂ)^2*(b:ℂ)^2) • (W*T))) (he : ‖((U*V) *ᵥ u) σ‖ ≤ 4) :
    ‖((W*T) *ᵥ u) σ‖ * ‖u σ‖ ≤ 4 := by
  have hj : Plain u := fun τ => Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (hv τ)).2.symm
  have hn : u σ ≠ 0 := by intro he; simp [he] at hp
  have h₀ : ‖u σ‖ = (u σ).re := by
    calc
      _ = ‖((u σ).re:ℂ)‖ := congrArg norm (real_eq hv σ).symm
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  obtain ⟨f,hf,hg,hr,hz,hm,hs,ht⟩ := hJ.coefficients hu hj hn
  have hm' : f.coeff 1 = 0 := by
    rw [hm,ha,hb,real_eq hU,real_eq hV]
    simp only [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hl : -(f.coeff 2/f.eval 0).re ≤ ((2:ℕ):ℝ)*(2*a*b/(u σ).re) := by
    rw [hs,hz,← real_eq hv σ,Complex.div_ofReal_re,← neg_div,← mul_div_assoc,
      Complex.ofReal_re,div_le_div_iff_of_pos_right hp]
    norm_num only [Nat.cast_ofNat,add_mulVec,sub_mulVec,smul_mulVec,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.re_ofReal_mul]
    linarith only [mul_nonneg (sq_nonneg a) (Complex.nonneg_iff.mp (hW σ)).1,
      mul_nonneg (sq_nonneg b) (Complex.nonneg_iff.mp (hT σ)).1,
      mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans he) (mul_pos h₁ h₂).le]
  have h := centered hg (hz.trans_ne hn) hr hf hm' (by positivity) hl
  rw [ht,hz,smul_mulVec,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,norm_pow,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h₁,
    abs_of_pos h₂,h₀] at h
  rw [h₀]
  apply le_of_mul_le_mul_left _ (show 0 < a^2*b^2 by positivity)
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h hp.le).trans_eq
  field_simp
  ring

end XY.Square.Height
