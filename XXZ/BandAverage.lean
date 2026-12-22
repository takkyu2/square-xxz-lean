module

public import XXZ.BandSlow

/-!
# Averaged X and W tests and their common upper bound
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

theorem caps (h : Mild l α) (hu : ∀ᶠ i in F, mass (α i) = 1) (hn : Scope l N)
    (ht : 0 < p.1) (he : 0 < ε) :
    ∀ᶠ i in F, size (avg l N i) (α i) ≤ magnetization p ^ 2 + ε := by
  obtain ⟨v,hv,hv',hh⟩ := regular h hu
  have h₁ := hn.ceiling hv hv' ht (show (Faint.half p)^2 < (magnetization p)^2/4+ε/16 by
    unfold Faint.half; linarith)
  have hb : ∀ᶠ i in F, ‖avg l N i‖ ≤ 1 := Eventually.of_forall fun _ => wide_norm ..
  have ht' := hh.symm.map (A₁:=avg l N) hb
  simp only [mulVec_sub] at ht'
  have h₂ := ht'.masses (hv.small.map (A₁:=avg l N) hb)
  filter_upwards [hn.inj,hu,h₁,h₂.eventually (ge_mem_nhds (show 0 < ε/16 by positivity)),
    (hn.ratio 2).eventually (ge_mem_nhds (show 0 < ε/8 by positivity))]
    with i hi hj hk hm ho
  have hl := (abs_le.mp (size_error (avg l N i) (α i))).2
  rw [hj,mul_one] at hl
  have hn' : ‖adOp (avg l N i)ᴴ (avg l N i)‖ ≤ ε/8 := (Tower.normal hi).trans ho
  linarith only [hl,hn',hm,hk,he]

theorem active_sum {J : Type} (s : Finset J) (f : J → Op X) (hf : ∀ j, Active (f j)) :
    Active (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have h : Ready (0 : Op X) := by
      intro t _
      rw [smul_zero,← zero_smul ℂ (1:Op X),Disk.basis_smul,Disk.basis_one]
      exact Disk.scalar_gen _
    intro r
    simpa using h
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf _).add ih

theorem active_avg (L R : ℕ) : Active (ax (wide L R false)) := by
  have h := active_sum univ (fun y => pauliX (windowMap L R y))
    (fun _ => active_x _)
  rw [ax,Tower.wide_adj,wide,wide,← smul_add,collective,collective,← sum_add_distrib,
    Complex.coe_smul]
  exact h.scale _

theorem delta_w (v : Wave X) (A : Op X) (x : X) :
    |Pulse.val v (ay A)-Pulse.val v (W x)| ≤ 2*‖ev v A - ev v (ladder x false)‖ := by
  rw [← site_w,ay_val,ay_val,← mul_sub,← Complex.sub_im,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)

theorem delta_x (v : Wave X) (A : Op X) (x : X) :
    |Pulse.val v (ax A)-Pulse.val v (pauliX x)| ≤ 2*‖ev v A - ev v (ladder x false)‖ := by
  rw [← site_x,ax_val,ax_val,← mul_sub,← Complex.sub_re,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)

end XY.Square.Band
