module

public import XXZ.BandsPair

/-!
# Exact discrete Fourier transform of energy moments and rational filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}

theorem wave_expand (hg : Ground t K (2*K) L ψ) (q : Bool) (f) (w : Site L → ℝ) :
    read hg.positive.isHermitian (Momentum.sample q w *ᵥ ψ) f =
      ∑ i, ∑ j, w i * w j * two hg q f i j := by
  rw [read_op,ev_post,sample_adj]
  simp only [Momentum.sample,Instrument.mode,sum_mul,mul_sum,ev_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul,two]
  ring

theorem fourier (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (p : Site L) :
    spectrum hg q p f = ∑ x, (tone p x).re * two hg q f 0 x := by
  have hm (i : Site L) :
      (∑ j, (cosWave p i*cosWave p j + sinWave p i*sinWave p j) * two hg q f i j) =
      ∑ x, (tone p x).re * two hg q f 0 x := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j =>
      (cosWave p i*cosWave p j + sinWave p i*sinWave p j) * two hg q f i j)]
    refine sum_congr rfl fun j _ => ?_
    rw [Equiv.coe_addLeft,displaced hl ht hg hr]
    congr 1
    conv_rhs => rw [← add_sub_cancel_left i j,tone_sub]
    simp only [cosWave,sinWave,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [spectrum_apply,wave_expand hg,wave_expand hg,← sum_add_distrib]
  simp only [← sum_add_distrib,← add_mul,hm,sum_const,card_univ,nsmul_eq_mul]
  change volume L * _ / volume L = _
  exact mul_div_cancel_left₀ _ (volume_pos _).ne'

theorem reverse_coeff (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (x : Site L) :
    two hg q f 0 (-x) = two hg q f 0 x := by
  rw [swapped,← displaced hl ht hg hr q (-x) x,neg_add_cancel]

theorem cosine_pair (x y : Site L) :
    ∑ p, (tone p x).re * (tone p y).re =
    ((if x=y then volume L else 0) + (if -x=y then volume L else 0))/2 := by
  have h₁ := congrArg Complex.re (sum_kernel x y)
  have h₂ := congrArg Complex.re (sum_kernel (-x) y)
  simp only [Complex.re_sum,apply_ite Complex.re,Complex.ofReal_re,Complex.zero_re,tone_neg,
    starRingEnd_self_apply] at h₁ h₂
  rw [← h₁,← h₂,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun p _ => by simp [Complex.mul_re]

theorem invert (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (x : Site L) :
    ∑ p, (tone p x).re * spectrum hg q p f = volume L * two hg q f 0 x := by
  simp only [fourier hl ht hg hr,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,cosine_pair,div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,
    ← sum_div,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,reverse_coeff hl ht hg hr,add_self_div_two]

end XY.Square.Bands
