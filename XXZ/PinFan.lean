module

public import XXZ.PinRelief
public import XXZ.Normal

/-!
# Compactness for simultaneous pinning limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {l : Filter ι} {Q : ι → ℂ → ℂ → ℂ}
  {n e R : ι → ℝ} {f : ℝ → ℝ} {H : ι → ℂ → ℂ}

structure Fan (l : Filter ι) (Q : ι → ℂ → ℂ → ℂ) (n e : ι → ℝ) (C : ℝ) (f : ℝ → ℝ) : Prop where
  lenses : ∀ᶠ i in l, Lens (Q i) (n i) C (e i)
  small : Tendsto e l (𝓝 0)
  rates : ∀ (x d : ℝ), 0 < x → 0 < d → ∀ R : ι → ℝ, (∀ᶠ i in l, R i ∈ Set.Icc d 1) →
    Tendsto (fun i => cost (Q i) (n i) (R i) x) l (𝓝 (f x))

def Growth (H : ι → ℂ → ℂ) (Q : ι → ℂ → ℂ → ℂ) (n R : ι → ℝ) (i : ι) :=
  DifferentiableOn ℂ (H i) right ∧ ∀ z ∈ right, ‖H i z‖ = Real.exp (cost (Q i) (n i) (R i) z)

theorem Fan.powers (h : Fan l Q n e C f) (hd : 0 < d) (hr : ∀ᶠ i in l, R i ∈ Set.Icc d 1) :
    ∃ H, ∀ᶠ i in l, Growth H Q n R i := by
  have he (i) : ∃ g : ℂ → ℂ, Lens (Q i) (n i) C (e i) → 0 < R i →
      DifferentiableOn ℂ g right ∧ ∀ z ∈ right, ‖g z‖ = Real.exp (cost (Q i) (n i) (R i) z) := by
    by_cases h' : Lens (Q i) (n i) C (e i) ∧ 0 < R i
    · obtain ⟨g,hg⟩ := h'.1.power h'.2
      exact ⟨g,fun _ _ => hg⟩
    exact ⟨0,fun hv hu => (h' ⟨hv,hu⟩).elim⟩
  choose H hH using he
  exact ⟨H,by filter_upwards [h.lenses,hr] with i hi hy; exact hH i hi (hd.trans_le hy.1)⟩

theorem Fan.bounded (h : Fan l Q n e C f) (hd : 0 < d) (hr : ∀ᶠ i in l, R i ∈ Set.Icc d 1)
    (hH : ∀ᶠ i in l, Growth H Q n R i) : BoundedNear l H right := by
  intro z hz
  let B (w : ℂ) := C*(|w.re|+|(w⁻¹).re|)+1
  have hn : z ≠ 0 := fun h => by simp [h,right] at hz
  have hb : ContinuousAt B z := by unfold B; fun_prop (disch := assumption)
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (open_right.mem_nhds hz)
    (hb.eventually (gt_mem_nhds (show B z < B z + 1 by linarith))))
  refine ⟨r,hp,fun w hw => (hs hw).1,Real.exp (B z + 1),?_⟩
  filter_upwards [h.lenses,hr,hH,h.small.eventually (ge_mem_nhds hd)] with i hi hy hg he w hw
  have hh := (hs hw).1
  have hu := hd.trans_le hy.1
  rw [hg.2 w hh,Real.exp_le_exp]
  refine (hi.cost hu hh).trans (le_trans ?_ (le_of_lt (show B w < B z + 1 from (hs hw).2)))
  exact add_le_add le_rfl ((div_le_one hu).mpr (le_trans he hy.1))

end XY.Square.Pin
