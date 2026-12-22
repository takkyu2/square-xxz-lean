module

public import XXZ.CuspRight

/-!
# Right-hand limit of the checkerboard Bragg weight for arbitrary choices of ground states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem axis (ht : 0 < t) (K : ℕ → ℝ) (w : ℕ → State)
    (hk : Tendsto K atTop (𝓝 (2*t))) (hr : ∀ i, 2*t < K i)
    (hw : ∀ i, Minimizes t (K i) (2*K i) (w i)) :
    Tendsto (fun i => bz (w i)) atTop (𝓝 (M t (2*t) (2*(2*t))^2/4)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η,g,_,hg,he⟩ := ti_subseq (m := w ∘ f) (fun _ => (hw _).1)
  have hh := (hk.comp hf).comp hg.tendsto_atTop
  have hs : Selected t η := by
    apply selects hh (fun _ => hr _) (tendsto_const_nhds (x:=(0:ℝ))) he
    intro i
    refine ⟨(hw _).1,?_⟩
    simp only [Function.comp_def,(hw _).pressure,neg_add_cancel,zero_mul,le_refl]
  rw [← order ht hs]
  exact ⟨g,Instrument.checker_continuity (by positivity) tendsto_const_nhds hh he hs.1
    (fun _ => ht) (fun _ => (show 0 < 2*t by positivity).trans (hr _)) (fun _ => hw _)⟩

end XY.Square.Cusp
