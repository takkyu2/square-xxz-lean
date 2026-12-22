module

public import XXZ.FaintMultiplier

/-!
# Quadratic amplification errors for single transitions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

omit [Fintype X] in
theorem amp_product (v : Wave X) (n : ℕ) (σ τ : Config X) :
    conj (amplify v n σ) * amplify v n τ =
    (↑(‖v σ‖*‖v τ‖) : ℂ) * (conj (ph (v σ)) * ph (v τ))^n := by
  rw [amplify,amplify,map_mul,map_pow,Complex.conj_ofReal,mul_pow,Complex.ofReal_mul]
  ring

omit [Fintype X] in
theorem ph_product (v : Wave X) (σ τ : Config X) :
    conj (v σ) * v τ = (↑(‖v σ‖*‖v τ‖) : ℂ) * (conj (ph (v σ)) * ph (v τ)) := by
  simpa only [amplify,pow_one,back] using amp_product v 1 σ τ

omit [Fintype X] in
theorem cost_product (v : Wave X) (n : ℕ) (σ τ : Config X) :
    ‖v σ‖*‖v τ‖ - (conj (amplify v n σ)*amplify v n τ).re ≤
      (n:ℝ)^2 * (‖v σ‖*‖v τ‖ - (conj (v σ)*v τ).re) := by
  have hz : ‖conj (ph (v σ))*ph (v τ)‖ = 1 := by simp [ph_unit]
  rw [amp_product,ph_product v,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (power_cos hz n)
    (mul_nonneg (norm_nonneg (v σ)) (norm_nonneg (v τ)))]

omit [Fintype X] in
theorem sine_product (v : Wave X) (n : ℕ) (σ τ : Config X) :
    |(conj (amplify v n σ)*amplify v n τ).im - n*(conj (v σ)*v τ).im| ≤
      (n:ℝ)^2 * (‖v σ‖*‖v τ‖ - (conj (v σ)*v τ).re) := by
  have hz : ‖conj (ph (v σ))*ph (v τ)‖ = 1 := by simp [ph_unit]
  have he := (Complex.abs_im_le_norm _).trans (power_error hz n)
  rw [← Complex.ofReal_natCast,Complex.sub_im,Complex.sub_im,Complex.one_im,sub_zero,
    Complex.im_ofReal_mul,Complex.sub_im,Complex.one_im,sub_zero] at he
  rw [amp_product,ph_product v,Complex.im_ofReal_mul,Complex.im_ofReal_mul,Complex.re_ofReal_mul,
    mul_left_comm (n:ℝ),← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v σ‖*‖v τ‖)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖v σ‖*‖v τ‖)).trans_eq
  ring

theorem sine (v : Wave X) (n : ℕ) (x : X) :
    |(ev (amplify v n) (ladder x false)).im - n*(ev v (ladder x false)).im| ≤
      (n:ℝ)^2 * ((ev (modulus v) (ladder x false)).re - (ev v (ladder x false)).re) := by
  simp only [ev,Complex.im_sum,Complex.re_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun σ _ => ?_)
  simp only [ladder_apply]
  split
  · simp only [modulus,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact sine_product v n σ _
  simp

end XY.Square.Faint
