module

public import XXZ.AzimuthEstimate
public import XXZ.ReachLimit

/-!
# From iterated source and volume tests to an honest minimizing state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

def Rule := (L : ℕ) → ℝ → ℝ → Wave (Site L) → Prop

theorem instance_box (ht : 0 < t) (hh : 0 < h) (L : ℕ) (K μ : ℝ) :
    ∃ q : Box t K μ, q.L = L ∧ q.h = h ∧ q.ε = h ∧ PureField q := by
  obtain ⟨E,v,hv,hu⟩ := uniform_field ht K μ hh.le L
  have hg := hv.modulus ht.le hh.le
  have hu' : UniformWave (modulus v) := by
    intro x
    funext σ
    exact congrArg (fun z : ℂ => (‖z‖:ℂ)) (congrFun (hu x) σ)
  exact ⟨fromField hh hg hu' (Upper.plain_modulus _) (fun σ => by simp [modulus]),
    rfl,rfl,rfl,E,pure_gap ..,hg⟩

theorem witness (ht : 0 < t) {Test : Rule}
    (h : ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ψ, FieldGround t K μ h E L ψ → Test L h E ψ) :
    ∃ ω, Minimizes t K μ ω ∧ ∃ σ : Series t K μ ω,
    ∀ i, ∃ E, (σ.p i).H = gapOp t K μ (σ.p i).h E (σ.p i).L ∧
      FieldGround t K μ (σ.p i).h E (σ.p i).L (σ.p i).v ∧
      Test (σ.p i).L (σ.p i).h E (σ.p i).v := by
  have hw (i : ℕ) : ∃ q : Box t K μ, i ≤ q.L ∧ q.ε = q.h ∧ q.h ≤ Reach.stepSize i ∧
      ∃ E, q.H = gapOp t K μ q.h E q.L ∧ FieldGround t K μ q.h E q.L q.v ∧ Test q.L q.h E q.v := by
    obtain ⟨L,hL,hi⟩ := (h.and (eventually_ge_atTop i)).exists
    obtain ⟨s,hs,hp,hu⟩ := (hL.and ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
      (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ≤ Reach.stepSize i from
        mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (Reach.stepSize_pos i))))).exists
    obtain ⟨q,hq,he,hf,E,hh,hg⟩ := instance_box ht hp L K μ
    subst L s
    exact ⟨q,hi,hf,hu,E,hh,hg,hs _ _ hg⟩
  choose q hq he hf E hE hg hT using hw
  let b (i : ℕ) : ProbeBox t K μ := ⟨(q i).L,(q i).h,E i,(q i).v,hg i,(q i).uniform,
    (q i).field.le,(hf i).trans (by unfold Reach.stepSize; rw [div_le_iff₀ (by positivity)]; simp)⟩
  have hu : Exhausts b :=
    ⟨tendsto_atTop_mono hq tendsto_id,squeeze_zero (fun i => (q i).field.le) hf Reach.stepSize_zero⟩
  obtain ⟨ω,hω,u,hg',hl⟩ := hu.sublimit
  have hs : Tendsto (fun i => (q (u i)).ε) atTop (𝓝 0) :=
    (hu.vanishes.comp hg'.tendsto_atTop).congr fun i => (he _).symm
  exact ⟨ω,hω,⟨fun i => q (u i),hu.large.comp hg'.tendsto_atTop,hs,hl⟩,
    fun _ => ⟨_,hE _,hg _,hT _⟩⟩

end XY.Square.Beacon
