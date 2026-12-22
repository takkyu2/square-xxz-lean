module

public import XXZ.ReachPowers

/-!
# Every logarithmic moment on the open ordered region
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

theorem Moment.bound {d : ℕ} (h : Moment d C s a) (hc : 1 ≤ C) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    a*Real.log (Real.exp 1+s)^d ≤ C*5^d := by
  have h₁ : 0 < Real.exp 1+s := by positivity
  have h₂ : 0 ≤ Real.log (Real.exp 1+s) :=
    Real.log_nonneg (by linarith only [Real.add_one_le_exp (1:ℝ),hs])
  by_cases he : s < 2
  · have hv : Real.log (Real.exp 1+s) ≤ 5 :=
      (Real.log_le_sub_one_of_pos h₁).trans (by linarith only [he,Real.exp_one_lt_d9])
    exact mul_le_mul (h.1.trans hc) (pow_le_pow_left₀ h₂ hv _) (by positivity) (by linarith)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (by linarith : 1 ≤ s) (by norm_num : (1:ℝ)<2)
  have hp : 0 < j := Nat.pos_of_ne_zero fun hz => by rw [hz] at hj'; norm_num at hj'; contradiction
  have hb : (1:ℝ) ≤ j := by exact_mod_cast hp
  have he' : Real.exp 1+s ≤ (2:ℝ)^j*5 := by
    rw [pow_succ] at hj'
    linarith only [hj',one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j),Real.exp_one_lt_d9]
  have hv : Real.log (Real.exp 1+s) ≤ (j:ℝ)*5 := by
    apply (Real.log_le_log h₁ he').trans
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) j),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),hb]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hv d) ha).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 j hp hj) (by positivity)

theorem domain_logs (hp : p ∈ domain) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ω, Minimizes p.1 p.2.1 p.2.2 ω → transverse ω = magnetization p →
      (∀ x, ‖spatialW ω x‖ * Real.log (Real.exp 1 + ‖x‖)^d ≤ B) ∧
      ∀ F, Euclidean p.1 p.2.1 p.2.2 ω F → ∀ s, 0 ≤ s →
        ‖temporalW F s‖ * Real.log (Real.exp 1 + s)^d ≤ B := by
  obtain ⟨_,_,D,δ,C,hD,hd,hd',hc,hf⟩ := domain_at hp
  obtain ⟨B,hb,hh⟩ := hf.moments (side_plane hp.1) hD hd hd' hc d
  refine ⟨B*5^d,by positivity,?_⟩
  intro ω hw hm
  obtain ⟨hx,ht⟩ := hh ω ⟨hw,hm⟩
  exact ⟨fun x => (hx x).bound hb (norm_nonneg _) (norm_nonneg _),
    fun F hF s hs => (ht F hF s hs).bound hb hs (norm_nonneg _)⟩

end XY.Square.Reach
