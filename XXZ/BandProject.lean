module

public import XXZ.BandLeak
public import XXZ.BandSlowView

/-!
# Polarization on the low-energy space with no spectral gap assumption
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

theorem real_polar (h : A.IsHermitian) (v w : Wave X) :
    Pulse.val (v+w) A - Pulse.val v A - Pulse.val w A = 2*(br w (A *ᵥ v)).re := by
  have hh := br_adj A w v
  rw [h.eq,br_flip (A *ᵥ w) v] at hh
  simp only [Pulse.val,← br_ev,mulVec_add,add_br,br_add,Complex.add_re]
  have he := congrArg Complex.re hh
  rw [Complex.conj_re] at he
  linarith

theorem polar (h : ∀ i, (P i).IsHermitian) (g : ∀ α, atRate d α →
    Tendsto (fun i => Pulse.val (α i) (P i)) F (𝓝 0)) (hv : atRate d α) (hw : atRate d β) :
    Tendsto (fun i => (br (β i) (P i *ᵥ α i)).re) F (𝓝 0) := by
  have he := (((g _ (hv.add hw)).sub (g _ hv)).sub (g _ hw)).div_const 2
  simp only [sub_zero,zero_div,real_polar (h _),mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at he
  exact he

theorem project_vanish (hp : Bound l P) (h : ∀ i, (P i).IsHermitian) (g : ∀ α, atRate d α →
    Tendsto (fun i => Pulse.val (α i) (P i)) F (𝓝 0)) (hv : atRate d α) :
    Tiny l (fun i => d.fast i *ᵥ (P i *ᵥ α i)) := by
  have he := polar h g hv (fast_rate d (hp.map hv.1))
  refine squeeze_zero (fun i => mass_nonneg _) (fun i => ?_) he
  rw [br_flip,Complex.conj_re,br_ev]
  exact cold_higher _ _ (inv_pos.mpr (d.pos i)).le

theorem local_band (hp : Bound l P) (h : ∀ i, (P i).IsHermitian) (g : ∀ α, atRate d α →
    Tendsto (fun i => Pulse.val (α i) (P i)) F (𝓝 0)) (hv : atRate d α) :
    Tendsto (fun i => Pulse.val (P i *ᵥ α i) (d.fast i)) F (𝓝 0) := by
  have ht := real_limit ((hp.map hv.1).pair (project_vanish hp h g hv))
  simpa only [br_ev,Complex.zero_re,Pulse.val] using ht

theorem project_ax (h : View d N) (hv : atRate d α) :
    Tiny l (fun i => d.fast i *ᵥ (ax (avg l N i) *ᵥ α i) -
      d.fast i *ᵥ (pauliX 0 *ᵥ α i)) := by
  let P : Ops l := fun i => ax (avg l N i) - pauliX 0
  have hp : Bound l P := by
    refine ⟨2*1+2*1,Eventually.of_forall fun i => ?_⟩
    unfold P
    rw [← site_x]
    exact (norm_sub_le ..).trans (add_le_add (ax_norm (wide_norm ..)) (ax_norm (ladder_op_norm ..)))
  have he := project_vanish hp (fun _ => (ax_h _).sub (Aim.herm_x _)) (fun v hu => by
    simpa only [P,Pulse.val_sub] using h.ax v hu) hv
  simpa only [P,sub_mulVec,mulVec_sub] using he

end XY.Square.Band
