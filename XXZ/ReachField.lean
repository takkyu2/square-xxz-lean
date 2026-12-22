module

public import XXZ.ReachZone

/-!
# Positive real-field selection over a connected patch with fixed volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

structure Choice (z : Parameters) (h : ℝ) (L : ℕ) where
  E : ℝ
  v : Wave (Site L)
  ground : FieldGround z.1 z.2.1 z.2.2 h E L v
  uniform : UniformWave v
  real : Upper.Plain v
  nn : ∀ σ, 0 ≤ (v σ).re

theorem choice_exists (hz : Side z) (hh : 0 < h) (L : ℕ) : Nonempty (Choice z h L) := by
  obtain ⟨E,v,hv,hu⟩ := uniform_field hz.1.pos z.2.1 z.2.2 hh.le L
  have hg := hv.modulus hz.1.pos.le hh.le
  have hu' : UniformWave (modulus v) := by
    intro x
    funext σ
    exact congrArg (fun z : ℂ => (‖z‖:ℂ)) (congrFun (hu x) σ)
  exact ⟨E,_,hg,hu',Upper.plain_modulus _,fun σ => by simp [modulus]⟩

def choose (hz : Side z) (hh : 0 < h) (L : ℕ) : Choice z h L :=
  Classical.choice (choice_exists hz hh L)

def snapshot (hz : Side z) (hh : 0 < h) (L : ℕ) : Family z :=
  let c := choose hz hh L
  fromField hh c.ground c.uniform c.real c.nn

theorem clean (hz : Side z) (hh : 0 < h) (L : ℕ) :
    PureField (snapshot hz hh L) := ⟨_,pure_gap ..,(choose hz hh L).ground⟩

theorem snapshot_eq {q : Family p} (hp : Side p) (hf : PureField q) :
    (snapshot hp q.field q.L).state = q.state := by
  obtain ⟨E,_,hg⟩ := hf
  have h' := (choose hp q.field q.L).ground
  exact same hp.1 q.field hg h'.unit (score_le h' hg.unit)

theorem snapshot_continuous (p : Parameters) (a : ℝ) (hh : 0 < h) (L : ℕ) :
    Continuous (fun z : area p a => (snapshot z.property.2 hh L).state) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let v := fun i => (choose (y i).property.2 hh L).v
  exact fixed_limit (v:=v) (z:=fun i => (y i).val) z.property.2.1 hh
    (choose z.property.2 hh L).ground (fun i => ⟨_,(choose (y i).property.2 hh L).ground⟩)
    (continuous_subtype_val.continuousAt.tendsto.comp hy)

theorem propagate {q : Family p} (hp : Side p) (ha : 0 < a) (hd : 0 < δ) (hc : 0 < C)
    (hq : PureField q) (hg : q.state ∈ gate δ C m)
    (hs : ∀ z : area p a, (snapshot z.property.2 q.field q.L).state ∈ gate δ C m →
      (snapshot z.property.2 q.field q.L).state ∈ gate (2*δ) (C/2) m) :
    ∀ z : area p a, (snapshot z.property.2 q.field q.L).state ∈ gate δ C m := by
  let _ : PreconnectedSpace (area p a) := isPreconnected_iff_preconnectedSpace.mp (convex_area p a).isPreconnected
  let f := fun z : area p a => (snapshot z.property.2 q.field q.L).state
  have hf : Continuous f := snapshot_continuous ..
  have h : IsClopen (f ⁻¹' gate δ C m) := by
    refine ⟨(closed_gate ..).preimage hf,isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    exact slack (hf.tendsto z) (hs z hz) hd hc
  have hi : (f ⁻¹' gate δ C m).Nonempty := by
    refine ⟨⟨p,in_area hp ha⟩,?_⟩
    change (snapshot hp q.field q.L).state ∈ gate δ C m
    rwa [snapshot_eq hp hq]
  intro z
  change z ∈ f ⁻¹' gate δ C m
  rw [h.eq_univ hi]
  exact Set.mem_univ _

end XY.Square.Reach
