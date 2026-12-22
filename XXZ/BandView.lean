module

public import XXZ.BandRate

/-!
# From normalized expectations to compression on low-energy vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem test_bound (hu : coherent p L R a b) (ha : 0 < a) (hb : 0 ≤ b)
    (A : Op (Site L)) (hn : ‖A‖ ≤ 4)
    (ht : ∀ u, |Pulse.val u A| ≤ 2*‖ev u (wide L R false)-ev u (ladder 0 false)‖)
    (v : Wave (Site L)) :
    |Pulse.val v A| ≤ 2*b*mass v + 4*Faint.cost p v/a := by
  have hm := mass_nonneg v
  have he := cost_nn p v
  by_cases h : a*mass v ≤ Faint.cost p v
  · apply (Kick.val_abs ..).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ ha]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hm) ha.le).trans
      (by linarith only [h])
  have hv : 0 < mass v := pos_of_mul_pos_right (he.trans_lt (lt_of_not_ge h)) ha.le
  have ht' := (ht (rescale v)).trans (mul_le_mul_of_nonneg_left
    (hu _ (rescale_ok hv) (by rw [rescale_cost,div_le_iff₀ hv]; exact le_of_not_ge h)) (by norm_num))
  rw [Pulse.val,rescale,ev_scale,Complex.smul_re,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,inv_pow,Real.sq_sqrt hv.le,abs_mul,abs_of_pos (inv_pos.mpr hv),inv_mul_le_iff₀ hv] at ht'
  exact ht'.trans (by rw [mul_comm (mass v)]; exact le_add_of_nonneg_right (by positivity))

theorem atRate.test (h : atRate d α) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (h₀ : Tendsto (fun i => d.s i/a i) F (𝓝 0)) (h₁ : Tendsto b F (𝓝 0))
    (hu : ∀ᶠ i in F, coherent (l.z i) (l.L i) (N i) (a i) (b i))
    (A : Ops l) (hn : ∀ i, ‖A i‖ ≤ 4)
    (ht : ∀ i v, |Pulse.val v (A i)| ≤ 2*‖ev v (avg l N i)-ev v (ladder 0 false)‖) :
    Tendsto (fun i => Pulse.val (α i) (A i)) F (𝓝 0) := by
  obtain ⟨⟨D,hD⟩,C,hC⟩ := h
  have hh := ((h₁.const_mul 2).mul_const D).add (h₀.const_mul (4*C))
  simp only [mul_zero,zero_mul,add_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hu,hD,hC] with i hi hj hk
  rw [Real.norm_eq_abs]
  apply (test_bound hi (ha i) (hb i) _ (hn i) (ht i) _).trans
  refine add_le_add (mul_le_mul_of_nonneg_left hj (mul_nonneg (by norm_num) (hb i))) ?_
  rw [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (ha _).le

theorem view (h : Scope l N) (d : Clock l) {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (h₀ : Tendsto (fun i => d.s i/a i) F (𝓝 0)) (h₁ : Tendsto b F (𝓝 0))
    (hu : ∀ᶠ i in F, coherent (l.z i) (l.L i) (N i) (a i) (b i)) :
    View d N := by
  refine ⟨h,fun v hv => ?_,fun v hv => ?_⟩
  · simp only [← Pulse.val_sub]
    apply hv.test ha hb h₀ h₁ hu _ _ (by simp only [Pulse.val_sub]; exact fun _ v => delta_x v _ _)
    intro i
    rw [← site_x]
    exact (norm_sub_le ..).trans ((add_le_add (ax_norm (wide_norm ..)) (ax_norm (ladder_op_norm ..))).trans
      (by norm_num))
  simp only [← Pulse.val_sub]
  apply hv.test ha hb h₀ h₁ hu _ _ (by simp only [Pulse.val_sub]; exact fun _ v => delta_w v _ _)
  intro i
  rw [← site_w]
  exact (norm_sub_le ..).trans ((add_le_add (ay_norm (wide_norm ..)) (ay_norm (ladder_op_norm ..))).trans
    (by norm_num))

end XY.Square.Band
