module

public import XXZ.DriveRigid

/-!
# Local variational inequality in a moving frame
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

theorem local_trial (h : UnitSoft l α) :
    ∃ ω, Local ω ∧ Tendsto (fun i => inBox (l.L i) (α i)) 𝒰 (𝓝 ω) := by
  let f i := inBox (l.L i) (α i)
  obtain ⟨ω,_,ht⟩ := bounded_compact.ultrafilter_le_nhds' (𝒰.map f)
    (h.2.mono fun i hi => mem_bounded.mpr (inBox_bound hi))
  have hh : Tendsto f 𝒰 (𝓝 ω) := ht
  refine ⟨ω,limit_local hh ?_,hh⟩
  intro X _ g
  filter_upwards [h.2,l.far.eventually (project_eventually_injective g)] with i hi hj
  simp only [f,inBox,relabel_comp]
  exact pull_ensemble (pure_ensemble hi) ⟨_,hj⟩

theorem local_cost (h : UnitSoft l α)
    (ht : Tendsto (fun i => inBox (l.L i) (α i)) 𝒰 (𝓝 ω)) (he : TI η) (n : ℕ) :
    total p.1 p.2.1 p.2.2 n (pull (liftSite n) ω) ≤
      volume n * densityEnergy p.1 p.2.1 p.2.2 η + surface p * (n+3:ℝ) := by
  have hh : Tendsto (fun i => pull (liftSite n) (inBox (l.L i) (α i))) 𝒰
      (𝓝 (pull (liftSite n) ω)) := (continuous_relabel (liftSite n)).continuousAt.tendsto.comp ht
  have hf := ((offer_cont n 0 η).tendsto _).comp (l.close.prodMk_nhds hh)
  have ha : 0 ≤ offer n 0 η p (pull (liftSite n) ω) + 0 := by
    apply ge_of_tendsto (hf.add h.1.zero)
    filter_upwards [h.2,l.far.eventually (eventually_ge_atTop n)] with i hi hj
    have hc := Pin.replace (l.z i) hj he hi (ground (l.z i) (l.L i))
    have hp : pull (liftSite n) (inBox (l.L i) (α i)) = pull (embed hj) (pureMoments (α i)) := by
      funext w
      simp only [pull_apply,inBox,relabel_comp]
      rfl
    simp only [Function.comp_apply,offer,hp,cost_eq,hi,mul_one,bottom,zero_mul,add_zero]
    linarith only [hc]
  simpa only [offer,zero_mul,add_zero,sub_nonneg] using ha

end XY.Square.Drive
