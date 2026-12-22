module

public import XXZ.DrivePower

/-!
# Phase coherence and a peak trial from a single moving frame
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

theorem domain (hp : p ∈ Drive.regular) : Radius.Domain p :=
  ⟨hp.1.1,hp.1.2,hp.2⟩

theorem lifted (ho : p ∈ Drive.regular) (m : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q L s} {R : ℕ}, 0 < s → s ≤ 1 →
      s^(m+1)*(R+3:ℝ) < δ → Radius.Frame p q (s^14) δ L →
      coherent q L R s ε := by
  obtain ⟨δ,hd,hh⟩ := Radius.testing (domain ho) m he
  refine ⟨δ,hd,?_⟩
  intro q L s R hs hs' hR hf v hv hc
  apply mean_bound
  intro y
  have hd' : Reach.span (liftSite R y) ≤ R+2 := by
    simp only [Reach.span,liftSite,Function.Embedding.coeFn_mk,Int.natAbs_natCast]
    have h₁ := ZMod.val_lt y.1
    have h₂ := ZMod.val_lt y.2
    omega
  have h₁ := hf.relax le_rfl (pow_pos hs 14) (pow_le_of_le_one hs.le hs' (by decide))
  have h₂ : Radius.Admissible p q L m s (R+2) δ :=
    ⟨hs,by unfold Radius.budget; push_cast; linarith only [hR],h₁⟩
  rw [norm_sub_rev]
  simpa only [zero_add,windowMap,Function.comp_apply] using
    (hh _ _ _ _ h₂ v hv hc 0 _ hd').le

theorem rotate_peak (hs : s ≤ 1) (hs' : 0 < s) (h : Sources.Polarized p q s ε L) :
    ∃ u : Wave (Site L), mass u = 1 ∧ Faint.cost q u ≤ s ∧
      magnetization p - ε ≤ Pulse.val u (W 0) := by
  obtain ⟨v,hv,hc,hw⟩ := h
  obtain ⟨u,rfl⟩ := Ray.quarter_surjective _ v
  refine ⟨u,by rwa [Ray.quarter_norm] at hv,?_,?_⟩
  · rw [← Aim.rotated_cost]
    exact hc.trans (pow_le_of_le_one hs'.le hs (by decide))
  rw [Pulse.val,← Pin.quarter_ev]
  change magnetization p - ε ≤ Pulse.val (Ray.quarter u) (pauliX 0)
  rw [← site_x,ax_val]
  exact hw

end XY.Square.Drive
