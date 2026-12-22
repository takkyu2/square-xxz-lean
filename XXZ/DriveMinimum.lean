module

public import XXZ.DriveLocale
public import XXZ.RecordLimit

/-!
# A spatial mean of any soft local limit minimizes the energy density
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

theorem spatial_minimum (h : UnitSoft l α) (hw : Local ω)
    (ht : Tendsto (fun i => inBox (l.L i) (α i)) 𝒰 (𝓝 ω)) :
    ∃ η : State, ∃ v : ℕ → ℕ, StrictMono v ∧ Minimizes p.1 p.2.1 p.2.2 η ∧
      Tendsto (fun i => Selection.image (pull (liftSite (v i)) ω)) atTop (𝓝 η) := by
  let m (L : ℕ) := pull (liftSite L) ω
  have hm (L) : m L ∈ ensembles (Site L) := hw (Site L) (liftSite L)
  obtain ⟨η,_,v,hv,he⟩ := bounded_compact.tendsto_subseq
    (x := fun n => Selection.image (m n)) (fun i => image_bounded (hm i))
  refine ⟨η,v,hv,⟨image_ti hm hv.tendsto_atTop he,?_⟩,he⟩
  intro ξ hx
  have hu : Tendsto (fun i => densityEnergy p.1 p.2.1 p.2.2 (Selection.image (m (v i)))) atTop (𝓝 (densityEnergy p.1 p.2.1 p.2.2 η)) := (continuous_densityEnergy p.1 p.2.1 p.2.2).continuousAt.tendsto.comp he
  have hz : Tendsto (fun n : ℕ => surface p / (n+3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  refine le_trans (le_of_tendsto_of_tendsto hu ((hz.comp hv.tendsto_atTop).const_add
    (densityEnergy p.1 p.2.1 p.2.2 ξ)) ?_) (add_zero _).le
  filter_upwards with i
  change densityEnergy p.1 p.2.1 p.2.2 (Selection.image (m (v i))) ≤
    densityEnergy p.1 p.2.1 p.2.2 ξ + surface p / (v i+3:ℝ)
  rw [image_energy _ _ _ (hm (v i))]
  rw [div_le_iff₀ (volume_pos _)]
  refine (local_cost h ht hx (v i)).trans_eq ?_
  rw [add_mul,mul_comm (volume _)]
  congr 1
  rw [volume_eq,sq,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end XY.Square.Drive
