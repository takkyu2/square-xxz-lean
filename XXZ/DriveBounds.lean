module

public import XXZ.DriveMeasure

/-!
# Squeezing a pulse envelope between fixed-window variational values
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

variable {G : ProbeValue l} {f₀ : ℝ → ℝ}

theorem pulse_upper (h : Support d (fun _ => 0) G f₀)
    (hg : ∀ i v, G i v ≤ -length l R i v) (ha : 0 < a) :
    ∃ v, UnitSoft l v ∧ f₀ a ≤ value l (score l R a 2) v := by
  obtain ⟨α,hu,hv⟩ := h.high a ha
  obtain ⟨v,hs,hw,he⟩ := regular (mild_flat hu) hu.unit
  refine ⟨v,⟨hs,hw⟩,?_⟩
  rw [share_value (score_bound ..) hu.small he]
  apply le_of_forall_pos_le_add
  intro ε hε
  apply ge_of_tendsto ((value_limit (score_bound ..) hu.small).add_const ε)
  filter_upwards [hv ε hε] with i hi
  rw [score_val,div_self (two_ne_zero (α:=ℝ)),one_mul,sub_eq_add_neg]
  exact hi.trans (add_le_add_left (add_le_add_right (hg _ _) _) _)

theorem pulse_lower (h : Support d (fun _ => 0) G f₀) (ha : 0 < a) (hu : Trial d α)
    (he : Tendsto (fun i => G i (α i) - -length l R i (α i)) 𝒰 (𝓝 0)) :
    a*value l (wField l) α - measure l R α ≤ f₀ a := by
  have hs : UnitSoft l α := ⟨trial_soft hu,hu.unit⟩
  have hw := ((value_limit (w_bound l) hu.flat.small).const_mul a).sub (measure_limit hs R)
  have hh := hw.add he
  rw [add_zero] at hh
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto hh
  filter_upwards [h.low a ha _ hu ε hε] with i hi
  simp only [wField]
  linarith only [hi]

theorem measure_cap (ht : 0 < p.1) (h : UnitSoft l α) (he : 0 < ε) :
    ∀ᶠ R in atTop, measure l R α ≤ magnetization p^2+ε := by
  have hv : Soft l.next (raised l α) := h.1.pull (Faint.first _)
  have hh := caps hv.mild ((Faint.first _).eventually h.2) l.scope ht he
  filter_upwards [eventually_curry_iff.mp hh] with R hi
  exact le_of_tendsto (measure_limit h R) hi

end XY.Square.Drive
