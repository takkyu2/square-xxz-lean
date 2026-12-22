module

public import XXZ.BeaconGrid

/-!
# Converting geometric scales to the three-fifths power of the natural logarithm
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

theorem log_le (hk : 1 ≤ k) (hs : 0 ≤ s) (hu : s ≤ threshold k) :
    (Real.log (Real.exp 1+s))^((3:ℝ)/5) ≤ 12*(k:ℝ)^6 := by
  have h₁ : 1 ≤ (k:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hk)
  have h₂ : Real.exp 1+s ≤ 4*threshold k := by
    have h : 1 ≤ threshold k := one_le_pow₀ (by norm_num)
    linarith only [hu,h,Real.exp_one_lt_d9]
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by norm_num) (by unfold threshold; positivity),threshold,Real.log_pow] at h₃
  push_cast at h₃
  have ht : Real.log (Real.exp 1+s) ≤ 12*(k:ℝ)^10 := by
    linarith only [h₁,h₃,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (by positivity : 0 ≤ (k:ℝ)^10)]
  have h₄ : 0 ≤ Real.log (Real.exp 1+s) :=
    Real.log_nonneg (by linarith only [hs,Real.add_one_le_exp (1:ℝ)])
  apply (Real.rpow_le_rpow h₄ ht (by norm_num : (0:ℝ) ≤ 3/5)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((10:ℕ):ℝ)*(3/5) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 12)
    (by norm_num : (3:ℝ)/5 ≤ 1)
  rw [Real.rpow_one] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem rate_le (hk : 2 ≤ k) (hs : 0 ≤ s) (hu : s ≤ threshold (k+1)) :
    rate k ≤ logEnvelope (1/100000) s := by
  have h₁ := log_le (Nat.succ_pos _) hs hu
  have h₂ : ((k+1:ℕ):ℝ)^6 ≤ 64*(k:ℝ)^6 := by
    have hh : ((k+1:ℕ):ℝ) ≤ 2*k := by exact_mod_cast (by omega : k+1 ≤ 2*k)
    exact (pow_le_pow_left₀ (by positivity) hh 6).trans_eq (by rw [mul_pow]; norm_num)
  have h₃ : (k:ℝ)^6 ≤ 64*(↑(k^6/32:ℕ):ℝ) := by
    have hh : 64 ≤ k^6 := Nat.pow_le_pow_left hk 6
    exact_mod_cast (show k^6 ≤ 64*(k^6/32) by omega)
  have h₄ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (k^6/32))
  have he : rate k = Real.exp (-(↑(k^6/32:ℕ):ℝ)*Real.log 2) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]; rfl
  rw [he,logEnvelope,Real.exp_le_exp]
  linarith only [h₁,h₂,h₃,h₄,Nat.cast_nonneg (α:=ℝ) (k^6/32)]

theorem threshold_mono : Monotone threshold :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 10))

theorem select (hs : threshold n ≤ s) :
    ∃ k ≥ n, threshold k ≤ s ∧ s ≤ threshold (k+1) := by
  have hh : ∃ l, s < threshold l := (high.eventually (eventually_gt_atTop s)).exists
  have hu := Nat.find_spec hh
  have he : n < Nat.find hh := lt_of_not_ge fun hi => (hu.not_ge ((threshold_mono hi).trans hs))
  let k := Nat.find hh - 1
  have h : k+1 = Nat.find hh := by unfold k; omega
  exact ⟨k,by omega,not_lt.mp (Nat.find_min hh (show k < Nat.find hh by omega)),h.symm ▸ hu.le⟩

theorem dominate (hn : 2 ≤ n) (hs : 0 ≤ s) (hc : 0 ≤ C) (ha : a ≤ 4)
    (h : ∀ k ≥ n, threshold k ≤ s → a ≤ C*rate k) :
    a ≤ (C+4/rate n)*logEnvelope (1/100000) s := by
  have hp : 0 < rate n := down_pos _
  rcases le_total s (threshold n) with he|he
  · have hm := rate_le hn hs (he.trans (threshold_mono (Nat.le_succ n)))
    apply ha.trans
    exact le_trans (b:=(4/rate n)*rate n) (by rw [div_mul_cancel₀ _ hp.ne'])
      (mul_le_mul (le_add_of_nonneg_left hc) hm hp.le (by positivity))
  obtain ⟨k,hk,h₁,h₂⟩ := select he
  exact (h k hk h₁).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
    (rate_le (hn.trans hk) hs h₂) (down_pos _).le (by positivity))

end XY.Square.Beacon
