module

public import XXZ.DriveMinimum
public import XXZ.DriveSeams

/-!
# At each fixed scale a translated window has at least the bulk condensate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

variable {ω η : State}

theorem window_spatial (ω : State) (n : ℕ) (F : Finset Cell) :
    window (spatial ω n) F = block n (fun i => window (drift (liftSite n i) ω) F) := by
  simp only [window,corr,spatial,block,Finset.sum_apply,Pi.smul_apply,
    Complex.re_sum,Complex.smul_re,smul_eq_mul,← sum_div,← mul_div_assoc,Finset.mul_sum]
  simp only [mul_div_assoc,Finset.sum_div]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem good_place (h : UnitSoft l α) (ha : Agree p.1 p.2.1 p.2.2)
    (F : Finset Cell) (hf : F.Nonempty) (he : 0 < ε) :
    ∃ x : Cell, ∀ᶠ i in (𝒰 : Filter ι),
      magnetization p^2/4 - ε < window (drift x (inBox (l.L i) (α i))) F := by
  obtain ⟨ω,hw,ht⟩ := local_trial h
  obtain ⟨η,v,hv,hm,hh⟩ := spatial_minimum h hw ht
  have hc : magnetization p^2/4 ≤ window η F := (ha.M_sq hm).symm.le.trans (condensate_le hm.1 hf)
  have ho := (continuous_window F).continuousAt.tendsto.comp (spatial_limit hv hw hh)
  obtain ⟨n,hn⟩ := (ho.eventually (lt_mem_nhds (show magnetization p^2/4 - ε < window η F by
    linarith only [hc,he]))).exists
  change magnetization p^2/4 - ε < window (spatial ω (v n)) F at hn
  rw [window_spatial] at hn
  have hx : ∃ x, magnetization p^2/4 - ε < window (drift x ω) F := by
    by_contra! hz
    exact hn.not_ge ((block_le (v n) (fun i => hz (liftSite (v n) i))).trans_eq (block_const ..))
  obtain ⟨x,hx⟩ := hx
  have hd : Continuous (drift x) := by unfold drift; fun_prop
  exact ⟨x,(((continuous_window F).comp hd).continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds hx)⟩

end XY.Square.Drive
