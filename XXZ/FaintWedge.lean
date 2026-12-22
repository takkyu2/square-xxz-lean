module

public import XXZ.FaintScale

/-!
# Real polarization of the zero-current identity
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

theorem imag_le (z w : ℂ) : |(conj z * w).im| ≤ ‖(‖w‖:ℂ)*z - (‖z‖:ℂ)*w‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hh := Complex.abs_im_le_norm (conj z * ((‖w‖:ℂ)*z - (‖z‖:ℂ)*w))
  rw [norm_mul, RCLike.norm_conj,mul_sub,mul_left_comm (conj z) (‖w‖:ℂ),Complex.conj_mul',
    mul_left_comm (conj z) (‖z‖:ℂ),Complex.sub_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul,
    ← Complex.ofReal_pow,Complex.ofReal_im,mul_zero,zero_sub,abs_neg,abs_mul,abs_norm] at hh
  have hne := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_left _ hne
  exact hh

theorem twin_mass (hv : Upper.Plain v) (hw : Upper.Plain w) :
    mass (v + Complex.I • w) = mass v + mass w := by
  simp only [mass,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
    Complex.conj_eq_iff_im.mp (hv σ),Complex.conj_eq_iff_im.mp (hw σ)]
  ring

theorem wedge (hv : Upper.Plain v) (hw : Upper.Plain w) [DecidableEq X] (x y : X) :
    |(br v (hop x y *ᵥ w)).re - (br w (hop x y *ᵥ v)).re| ≤
      error (v+Complex.I • w) x y := by
  by_cases h : x = y
  · subst y
    have he := br_adj (hop x x) v w
    rw [hop_adj,br_flip] at he
    rw [← he,Complex.conj_re,sub_self,abs_zero]
    exact error_nn ..
  simp only [br,Complex.re_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun σ _ => ?_)
  rw [hop_action h,hop_action h]
  split
  · let τ := Diag.flip x y σ
    change |(conj (v σ) * w τ).re - (conj (w σ) * v τ).re| ≤ _
    apply le_trans _ (imag_le _ _)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.I_im,Complex.I_re,
      fun z => Complex.conj_eq_iff_im.mp (hv z),fun z => Complex.conj_eq_iff_im.mp (hw z),
      zero_mul,one_mul,mul_zero,add_zero,zero_add,neg_zero,neg_mul,sub_eq_add_neg]
    exact le_rfl
  simp

theorem Soft.wedge (hv : Soft l α) (hw : Soft l β) (ht : 0 < p.1)
    (hu : ∀ᶠ i in F, mass (α i) = 1)
    (hr : ∀ᶠ i in F, Upper.Plain (α i)) (hr' : ∀ᶠ i in F, Upper.Plain (β i))
    (x y : Cell) :
    Tendsto (fun i =>
      (br (α i) (hop (project (l.L i) x) (project (l.L i) y) *ᵥ β i)).re -
      (br (β i) (hop (project (l.L i) x) (project (l.L i) y) *ᵥ α i)).re) F (𝓝 0) := by
  have he := hv.add (hw.smul Complex.I)
  have hm : ∀ᶠ i in F, 1 ≤ mass (α i + Complex.I • β i) := by
    filter_upwards [hu,hr,hr'] with i hi hj hk
    rw [twin_mass hj hk,hi]
    exact le_add_of_nonneg_right (mass_nonneg _)
  refine squeeze_zero_norm' ?_ (he.error_zero hm ht x y)
  filter_upwards [hr,hr'] with i hi hj
  rw [Real.norm_eq_abs]
  exact Faint.wedge hi hj _ _

end XY.Square.Faint
