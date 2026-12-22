module

public import XXZ.CuspLimit

/-!
# Selection by an arbitrarily small positive exchange anisotropy, including approximate minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

variable {u r e : ℕ → ℝ} {v : ℕ → State}

def Close (t K e : ℝ) (ω : State) :=
  TI ω ∧ densityEnergy t K (2*K) ω + pressure t K (2*K) ≤ e*(K-2*t)

theorem avoids (hw : Close t K a ω) (hk : 2*t < K)
    (hη : Minimizes t (2*t) (2*(2*t)) η) : centeredZ ω ≤ centeredZ η + a := by
  obtain ⟨ξ,hξ⟩ := ti_exists t K (2*K)
  have hl := hξ.2 η hη.1
  have hu := hw.2
  rw [hξ.pressure] at hl
  have he := hη.2 ω hw.1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hk)
  unfold centeredZ
  unfold densityEnergy at *
  linarith only [hl,hu,he]

theorem min_close (hu : Tendsto u atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 K))
    (he : Tendsto e atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 ω))
    (h : ∀ i, Close (u i) (r i) (e i) (v i)) : Minimizes t K (2*K) ω := by
  have hz := hu.prodMk_nhds (hr.prodMk_nhds (hr.const_mul 2))
  have hb := (energy_continuous.continuousAt.tendsto.comp (hz.prodMk_nhds hv)).add
    (pressure_continuous.continuousAt.tendsto.comp hz)
  have hh := le_of_tendsto_of_tendsto' hb (he.mul (hr.sub (hu.const_mul 2))) (fun i => (h i).2)
  have ht := limit_ti hv (Eventually.of_forall fun i => (h i).1)
  have hl := variational_bound t K (2*K) ht
  apply min_iff.mpr
  refine ⟨ht,?_⟩
  change densityEnergy t K (2*K) ω + pressure t K (2*K) ≤ 0 * _ at hh
  linarith

theorem selects (hr : Tendsto r atTop (𝓝 (2*t))) (hk : ∀ i, 2*t < r i)
    (he : Tendsto e atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 ω))
    (h : ∀ i, Close t (r i) (e i) (v i)) : Selected t ω := by
  refine ⟨min_close tendsto_const_nhds hr he hv h,?_⟩
  intro η hη
  have hc : Continuous centeredZ := by unfold centeredZ pairs rho joint; fun_prop
  simpa using le_of_tendsto_of_tendsto' (hc.continuousAt.tendsto.comp hv)
    (he.const_add (centeredZ η)) (fun i => avoids (h i) (hk i) hη)

end XY.Square.Cusp
