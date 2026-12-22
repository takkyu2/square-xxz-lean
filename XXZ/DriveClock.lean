module

public import XXZ.DriveClear

/-!
# Choosing a common pulse scale for two soft states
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

theorem trial_of_cost (d : Clock l) (hu : ∀ᶠ i in (𝒰 : Filter ι), mass (α i) = 1)
    (hc : ∀ᶠ i in (𝒰 : Filter ι), Faint.cost (l.z i) (α i) ≤ d.s i^7) :
    Trial d α := by
  refine ⟨hu,squeeze_zero' (Eventually.of_forall fun i => div_nonneg (cost_nn ..)
    (pow_pos (d.pos i) _).le) ?_ d.zero⟩
  filter_upwards [hc] with i hi
  rw [div_le_iff₀ (pow_pos (d.pos i) _),← pow_succ']
  exact hi

theorem clock_pair (ha : UnitSoft l α) (hb : UnitSoft l β) :
    ∃ d : Clock l, Trial d α ∧ Trial d β := by
  have h (n) : ∀ᶠ i in (𝒰 : Filter ι), Faint.cost (l.z i) (α i) ≤ stepSize n ^ 7 ∧
      Faint.cost (l.z i) (β i) ≤ stepSize n ^ 7 :=
    (ha.1.zero.eventually (ge_mem_nhds (pow_pos (stepSize_pos n) 7))).and
      (hb.1.zero.eventually (ge_mem_nhds (pow_pos (stepSize_pos n) 7)))
  obtain ⟨N,hN,_,he⟩ := diagonalize l.far h
  let d : Clock l := ⟨fun i => stepSize (N i),fun i => stepSize_pos _,stepSize_zero.comp hN⟩
  exact ⟨d,trial_of_cost d ha.2 (he.mono fun _ hi => hi.1),trial_of_cost d hb.2 (he.mono fun _ hi => hi.2)⟩

theorem value_w_one (h : UnitSoft l α) : |value l (wField l) α| ≤ 1 :=
  le_of_tendsto (value_limit (w_bound l) h.1.small).abs
    (h.2.mono fun _ hi => (probe_W _).size _ hi)

theorem value_w_cap (ht : 0 < p.1) (h : UnitSoft l α) :
    value l (wField l) α ≤ magnetization p := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto (value_limit (w_bound l) h.1.small)
  filter_upwards [Aim.cap h.1 h.2 ht he] with i hi
  rw [wField,← site_w,ay_val]
  linarith only [hi 0,(abs_le.mp (Complex.abs_im_le_norm (ev (α i) (ladder 0 false)))).1]

theorem of_hit (h : Pin.hit p q ε (fun _ : Fin 1 => (0:Site L))) :
    ∃ u : Wave (Site L), mass u = 1 ∧ Faint.cost q u < ε ∧
      magnetization p - ε < Pulse.val u (W 0) := by
  obtain ⟨v,hv,hc,hw⟩ := h
  obtain ⟨u,rfl⟩ := Ray.quarter_surjective _ v
  refine ⟨u,by rwa [Ray.quarter_norm] at hv,?_,?_⟩
  · rw [← Aim.rotated_cost,cost_eq,hv,mul_one]
    exact hc
  rw [Pulse.val,← Pin.quarter_ev]
  change magnetization p - ε < Pulse.val (Ray.quarter u) (pauliX 0)
  rw [← site_x,ax_val]
  exact hw 0

end XY.Square.Drive
