module

public import XXZ.DecayPath
public import XXZ.DecaySquare

/-!
# From a time probe to a spatially averaged fluctuation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def stack (q : Box t K μ) (L : ℕ) :=
  ∑ x : Site L, W (project q.L (liftSite L x)) *ᵥ q.v

theorem stack_mass (q : Box t K μ) (L : ℕ) :
    mass (stack q L) = 4*(volume L)^2 * XY.sample L (k q.state) := by
  have he : (br (stack q L) (stack q L)).re = mass (stack q L) := by
    rw [br_self,Complex.ofReal_re]
  rw [← he,Gram.sample_eq]
  have hv := volume_pos L
  rw [mul_assoc,← mul_div_assoc ((volume L)^2),mul_div_cancel_left₀ _ (by positivity : (volume L)^2 ≠ 0)]
  simp only [stack,sum_br,br_sum,br_mul,(Ray.W_h _).eq,uniform_eval q.uniform,Complex.re_sum,
    Gram.cross,Finset.mul_sum,k,Box.state]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairing {X : Type} [Fintype X] {u : Wave X} (hu : mass u ≤ 1)
    (v : Wave X) (V N : ℝ) (hn : 0 ≤ N) :
    2 * V * Real.sqrt N * (br u v).re ≤ V^2 + N * mass v := by
  have he := mass_nonneg ((V:ℂ) • u - ((Real.sqrt N:ℝ):ℂ) • v)
  have hs : 0 ≤ (br ((V:ℂ) • u - ((Real.sqrt N:ℝ):ℂ) • v)
    ((V:ℂ) • u - ((Real.sqrt N:ℝ):ℂ) • v)).re := by rw [br_self,Complex.ofReal_re]; exact he
  rw [sub_br] at hs
  simp only [smul_br,Complex.conj_ofReal,br_sub,br_smul,br_self,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,br_re_flip v u] at hs
  simp only [mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hu (sq_nonneg V),
    congrArg (fun a => a * mass v) (Real.sq_sqrt hn)]

theorem field_sum (q : Box t K μ) (u : Wave (Site q.L)) (L : ℕ) :
    (br u (stack q L)).re = ∑ v, field q u (liftSite L v) := by
  simp only [stack,br_sum,Complex.re_sum,field]

theorem path_time (hq : PureField q) (hr : Zone t K) (hc : StepCost q D)
    (hn : 0 ≤ D) (hs : (L+3:ℝ)^3 ≤ s) :
    2 * Real.sqrt (L+3:ℝ) * field q (hot q s) 0 ≤
      1 + 4 * (L+3:ℝ) * XY.sample L (k q.state) + 4*D := by
  have he := sum_le_sum (s := univ) (fun x _ => shift_bound hq hr hc hn hs x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← field_sum] at he
  have hp' := volume_pos L
  change volume L * _ ≤ _ + volume L * _ at he
  have hv := pairing (hot_bound hq hr ((by positivity : (0:ℝ) ≤ (L+3:ℝ)^3).trans hs))
    (stack q L) (volume L) (L+3:ℝ) (by positivity)
  rw [stack_mass] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (volume L)^2)
  linarith only [hv,mul_le_mul_of_nonneg_left he hp'.le]

theorem finite_time {q : Box t K (2*K)} (hq : PureField q) (hr : Zone t K) (hk : 0 ≤ K)
    (hp : Even (q.L+3)) (hs : (L+3:ℝ)^3 ≤ s) :
    2 * Real.sqrt (L+3:ℝ) * field q (hot q s) 0 ≤
      1 + 4 * (L+3:ℝ) * XY.sample L (k q.state) + 4*loss t :=
  path_time hq hr (fun {_} hu => step_bound hq hr hk hp hu)
    (by have ht := hr.pos; unfold loss; positivity) hs

end XY.Square.Decay
