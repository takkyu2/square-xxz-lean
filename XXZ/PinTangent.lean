module

public import XXZ.PinFan

/-!
# The analytic tangent selected by positive sources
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

structure Tangent (f : ℝ → ℝ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G right
  real : ∀ x : ℝ, 0 < x → G x = (Real.exp (2*f x) : ℂ)

theorem Tangent.unique (h : Tangent f F) (k : Tangent f G) : Set.EqOn F G right :=
  real_unique h.diff k.diff (fun x hx => (h.real x hx).trans (k.real x hx).symm)

theorem Tangent.value (h : Tangent f G) (hx : 0 < x) : ‖G x‖ = Real.exp (2*f x) := by
  rw [h.real x hx,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Fan.select [l.NeBot] (h : Fan l Q n e C f) (hd : 0 < d)
    (hr : ∀ᶠ i in l, R i ∈ Set.Icc d 1) :
    ∃ G, Tangent f G ∧ ∀ z ∈ right, ∀ A : ℝ,
      (∀ᶠ i in l, A ≤ cost (Q i) (n i) (R i) z + cost (Q i) (n i) (R i) (conj z)) →
        Real.exp A ≤ ‖G z‖ := by
  obtain ⟨H,hH⟩ := h.powers hd hr
  obtain ⟨u,F,hu,hf,hg⟩ := normal open_right (h.bounded hd hr hH) (hH.mono fun i hi => hi.1)
  refine ⟨mirror F,⟨reflect_diff hf,?_⟩,?_⟩
  · intro x hx
    have hv : ‖F x‖ = Real.exp (f x) := by
      refine tendsto_nhds_unique (hg _ (real_mem hx)).norm
        (((h.rates x d hx hd R hr).rexp.mono_left hu).congr' ?_)
      filter_upwards [hH.filter_mono hu] with i hi
      exact (hi.2 _ (real_mem hx)).symm
    rw [reflect_real,hv,two_mul,Real.exp_add,Complex.ofReal_mul,sq]
  intro z hz A hA
  have hc : conj z ∈ right := hz
  rw [reflect_norm]
  apply ge_of_tendsto ((hg z hz).norm.mul (hg _ hc).norm)
  filter_upwards [hH.filter_mono hu,hA.filter_mono hu] with i hi ha
  change Real.exp A ≤ ‖H i z‖ * ‖H i (conj z)‖
  rw [hi.2 _ hz,hi.2 _ hc,← Real.exp_add,Real.exp_le_exp]
  exact ha

theorem Fan.tangent [l.NeBot] (h : Fan l Q n e C f) : ∃ G, Tangent f G := by
  obtain ⟨G,hg,_⟩ := h.select (R:=fun _ => 1) zero_lt_one
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)
  exact ⟨G,hg⟩

end XY.Square.Pin
