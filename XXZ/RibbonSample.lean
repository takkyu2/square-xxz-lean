module

public import XXZ.RibbonBeam

/-!
# Uniform real accuracy for an analytic approximation to the top eigenvalue
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

structure Lane (S : Set ℂ) (A B : Op X) : Prop where
  hermA : A.IsHermitian
  hermB : B.IsHermitian
  good : ∀ z ∈ S, Ready (beam A B z)

theorem sample (hs : IsOpen S) (hc : IsSimplyConnected S) (hf : ∀ z ∈ S, conj z ∈ S)
    (h : Lane S A B) (he : 0 < ε) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G S ∧
      (∀ z ∈ S, ‖G z‖ ≤ Real.exp (2*(top A B z.re + ε))) ∧
      ∀ x : ℝ, (x:ℂ) ∈ S → ∃ v : ℝ, G x = (v:ℂ) ∧
        v ∈ Set.Icc (Real.exp (2*(top A B x - ε))) (Real.exp (2*(top A B x + ε))) := by
  obtain ⟨φ,C,hm⟩ := meter X
  let β := (C+1)/ε
  have hb : 0 < β := div_pos (by linarith [hm.nn]) he
  have hh : C ≤ β * ε := by unfold β; rw [div_mul_cancel₀ _ he.ne']; linarith
  have hn (z) (hz : z ∈ S) : read φ A B β z ≠ 0 := by
    rw [read,Complex.coe_smul]
    exact hm.alive ((h.good _ hz).good hb.le)
  obtain ⟨F,hd,hu⟩ := exponential_power_on hc hs (read_diff φ A B β).differentiableOn hn β⁻¹ 0
  have ha (z) (hz : z ∈ S) : ‖F z‖ ≤ Real.exp (top A B z.re+ε) := by
    rw [hu z hz,Real.exp_le_exp,add_zero,inv_mul_le_iff₀ hb]
    refine (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn z hz))).mpr
      ((read_upper hm h.hermA h.hermB hb.le _).trans (Real.exp_le_exp.mpr ?_))
    linarith
  have hl (x : ℝ) (hx : (x:ℂ) ∈ S) : Real.exp (top A B x-ε) ≤ ‖F x‖ := by
    rw [hu x hx,Real.exp_le_exp,add_zero,le_inv_mul_iff₀ hb]
    refine (Real.le_log_iff_exp_le (norm_pos_iff.mpr (hn _ hx))).mpr
      (le_trans (Real.exp_le_exp.mpr ?_) (read_lower hm h.hermA h.hermB hb.le _))
    linarith
  refine ⟨mirror F,mirror_diff hs hf hd,?_,?_⟩
  · intro z hz
    rw [reflect_norm,two_mul,Real.exp_add]
    exact mul_le_mul (ha z hz) (ha _ (hf z hz)) (norm_nonneg _) (Real.exp_pos _).le
  intro x hx
  refine ⟨‖F x‖^2,by rw [reflect_real,Complex.ofReal_pow],?_⟩
  simp only [two_mul,Real.exp_add,sq,Set.mem_Icc]
  exact ⟨mul_self_le_mul_self (Real.exp_pos _).le (hl _ hx),
    mul_self_le_mul_self (norm_nonneg _) (by rw [← Real.exp_add]; exact ha _ hx)⟩

end XY.Square.Ribbon
