module

public import XXZ.PivotOpen
public import XXZ.ReachContinuous

/-!
# Joint continuity up to and along the antiferromagnetic isotropic face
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

def region : Set Parameters := {p | 0 < p.1 ∧ -(2*p.1) < p.2.1 ∧ p.2.1 ≤ 2*p.1}

theorem inside (hp : p ∈ region) : Reach.Side p :=
  ⟨⟨hp.1,abs_le.mpr ⟨hp.2.1.le,hp.2.2⟩⟩,hp.2.1⟩

theorem field_continuous (hp : p ∈ region) (hk : p.2.1 = 2*p.1) (hu : p.2.2 ≠ 4*p.1)
    (hm : 0 < magnetization p) : ContinuousWithinAt magnetization region p := by
  have ho : p ∈ Drive.regular := ⟨⟨hp.1,Or.inr ⟨hk,hu⟩⟩,hm⟩
  have hz : ∀ᶠ q : Parameters in 𝓝 p, q.2.2 ≠ 4*q.1 :=
    (isOpen_ne_fun continuous_snd.snd (continuous_const.mul continuous_fst)).mem_nhds hu
  refine tendsto_order.mpr ⟨?_,fun b hb => (M_upper p b hb).filter_mono nhdsWithin_le_nhds⟩
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hz,
    mem_nhdsWithin_of_mem_nhds (iteration ho (sub_pos.mpr hc'))] with q hq hx he
  have hw : q ∈ Drive.qualified := by
    refine ⟨hq.1,?_⟩
    rcases hq.2.2.eq_or_lt with h|h
    · exact Or.inr ⟨h,hx⟩
    exact Or.inl (abs_lt.mpr ⟨hq.2.1,h⟩)
  linarith only [hc,comparison hw (he hw)]

theorem center_continuous (hp : p ∈ region) (hk : p.2.1 = 2*p.1) (hu : p.2.2 = 4*p.1)
    (hm : 0 < magnetization p) : ContinuousWithinAt magnetization region p := by
  have hs := inside hp
  have hx : Seed.Slice p.1 p.2.1 p.2.2 :=
    ⟨hs.1,Or.inr ⟨by linarith only [hk,hp.1],by linarith only [hk,hu]⟩⟩
  obtain ⟨D,δ,C,a,-,hd,-,-,ha,hf⟩ := Reach.neighborhood hx hm
  have he := Reach.continuous_area hd hf p (Reach.in_area hs ha)
  apply he.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p ha)]
    with q hq hq'
  exact ⟨hq',inside hq⟩

theorem continuous_region : ContinuousOn magnetization region := by
  intro p hp
  rcases hp.2.2.eq_or_lt with hk|hk
  · rcases (show 0 ≤ magnetization p from M_nonneg ..).eq_or_lt with he|he
    · exact (M_zero_continuous p he.symm).continuousWithinAt
    by_cases hu : p.2.2 = 4*p.1
    · exact center_continuous hp hk hu he
    exact field_continuous hp hk hu he
  exact (continuity ⟨hp.1,abs_lt.mpr ⟨hp.2.1,hk⟩⟩).continuousWithinAt

end XY.Square.Pivot
