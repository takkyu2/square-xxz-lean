module

public import XXZ.PivotGain

/-!
# Fixed neutral measurements in nearby systems and on all periodic grounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem local_read (h : PatchOp P) :
    ∃ f : State → ℝ, Continuous f ∧ (∀ L (ψ : Wave (Site L)), (ev ψ (P L 0)).re = f (inBox L ψ)) ∧
      ∀ (q : Parameters) η, Minimizes q.1 q.2.1 q.2.2 η → measureAt q.1 q.2.1 q.2.2 η P = f η := by
  suffices ∀ z : ℂ, ∃ f : State → ℝ, Continuous f ∧
      (∀ L (ψ : Wave (Site L)), (z*ev ψ (P L 0)).re = f (inBox L ψ)) ∧
      ∀ (q : Parameters) η, Minimizes q.1 q.2.1 q.2.2 η →
        sensor q.1 q.2.1 q.2.2 η (z • Pulse.orbit P) = f η by
    simpa only [one_mul,one_smul] using! this 1
  induction h with
  | atom u =>
    intro z
    refine ⟨fun ω => (z * ω u).re,by fun_prop,?_,?_⟩
    · intro L ψ
      rw [atWord,Expansion.atSite,show shiftMap L 0 = project L from funext fun i => zero_add _]
      rfl
    intro q η h
    rw [orbit_atWord,(sensor_spec h).2]
  | plus _ _ ha hb =>
    intro z
    obtain ⟨f,hf,h₁,h₂⟩ := ha z
    obtain ⟨g,hg,h₃,h₄⟩ := hb z
    refine ⟨_,hf.add hg,?_,?_⟩
    · intro L ψ
      rw [Pi.add_apply,Pi.add_apply,ev_add,mul_add,Complex.add_re,h₁,h₃,Pi.add_apply]
    intro q η h
    rw [map_add,smul_add,map_add,h₂ q η h,h₄ q η h,Pi.add_apply]
  | scale _ z ha =>
    intro r
    simpa only [Pi.smul_apply,ev_smul,map_smul,smul_smul,mul_assoc] using ha (r*z)

theorem nearby {s : Set State} (hs : IsOpen s)
    (h : ∀ ω, Minimizes p.1 p.2.1 p.2.2 ω → ω ∈ s) :
    ∀ᶠ q in 𝓝 p, ∀ ω, Minimizes q.1 q.2.1 q.2.2 ω → ω ∈ s := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨z,hz,hb⟩ := exists_seq_forall_of_frequently he
  push Not at hb
  choose v hv hn using hb
  obtain ⟨ω,u,_,hu,hw⟩ := ti_subseq (m:=v) (fun i => (hv i).1)
  have hω := min_limit (hz.comp hu.tendsto_atTop) hw (fun n => hv _)
  obtain ⟨i,hi⟩ := (hw.eventually (hs.mem_nhds (h _ hω))).exists
  exact hn _ hi

theorem neutral_transfer (hp : p ∈ Drive.regular) (hw : Minimizes p.1 p.2.1 p.2.2 ω)
    (hg : Grade 0 P) (ha : a < measureAt p.1 p.2.1 p.2.2 ω P) :
    ∀ᶠ q in 𝓝 p, q ∈ Drive.qualified → ∀ᶠ L in atTop,
    ∀ ψ, Ground q.1 q.2.1 q.2.2 L ψ → a < (ev ψ (P L 0)).re := by
  obtain ⟨f,hf,h₁,h₂⟩ := local_read (local_of_grade hg)
  have hs : IsOpen {η | a < f η} := isOpen_lt continuous_const hf
  have he (η) (hη : Minimizes p.1 p.2.1 p.2.2 η) : η ∈ {η | a < f η} := by
    change a < f η
    rwa [← h₂ _ _ hη,hg.same hη hw (Drive.agree_of hp.1 _ _ hη hw)]
  filter_upwards [nearby hs he] with q hq hq'
  filter_upwards [box_eventually hq'.1 hs hq] with L hL ψ hv
  rw [h₁]
  exact hL ψ hv

end XY.Square.Pivot
