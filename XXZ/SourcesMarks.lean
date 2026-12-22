module

public import XXZ.SourcesSpeed

/-!
# Joint near-polarization at excess negligible on the moving source scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι} {d : Regime U p}

def Meets (p q : Parameters) (s ε : ℝ) (P : κ → Site L) :=
  ∃ ψ : Wave (Site L), mass ψ = 1 ∧
    energy q.1 q.2.1 q.2.2 L ψ - Pin.bottom q L < s*ε ∧
    ∀ i, magnetization p - ε < 2*(ev ψ (ladder (P i) false)).re

theorem Prepared.joint (h : Prepared d) (he : 0 < ε) (j : Marks d (Fin n)) :
    ∀ᶠ i in (U : Filter ι), Meets p (d.road.z i) (d.s i) ε (j i) := by
  have hg : Tests U (fun i => group (j i)) n :=
    Eventually.of_forall fun i => group_probe _
  have hp : Tests U (fun i => W (0:Site (d.road.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  have h₁ := (complete d).tend hg
  have h₂ := ((complete d).order hp).tend_const (show 0 < (n:ℝ)+1 by positivity)
  have hx := h₁.sub (h₂.const_mul (n-1:ℝ))
  change Tendsto _ _ (𝓝 (speed U (scaled d) (fun i => group (j i)) - (n-1:ℝ)*origin d)) at hx
  rw [group_origin d j] at hx
  have hy := ((stage_small U).mono_right nhdsWithin_le_nhds).mul_const (n:ℝ)
  rw [zero_mul] at hy
  have hh : magnetization p - ε < n*origin d - (n-1:ℝ)*origin d := by
    linarith only [h.origin_le,he]
  have hu : ∀ᶠ i in stages U, Meets p (d.road.z i.2) (d.s i.2) ε (j i.2) := by
    filter_upwards [hx.eventually (lt_mem_nhds hh),hy.eventually (gt_mem_nhds he),
      (stage_late U).eventually d.road.zone,(stage_late U).eventually d.pos,
      (stage_small U).eventually self_mem_nhdsWithin] with i hi hi' hz hs ht
    obtain ⟨v,hv,hb,hk⟩ := joint_trial hz (j i.2) (mul_pos hs ht)
    rw [mul_assoc] at hb
    simp only [scaled,scaled_rate hz hs (group_probe _).herm,
      scaled_rate hz hs (probe_W _).herm,← mul_assoc (d.s i.2)] at hi
    exact ⟨v,hv,hb.trans_lt (mul_lt_mul_of_pos_left hi' hs),fun k => lt_of_lt_of_le hi (hk k)⟩
  rw [stages,eventually_curry_iff] at hu
  exact hu.exists.choose_spec

theorem Prepared.trial (h : Prepared d) (he : 0 < ε) (j : Marks d κ) :
    ∀ᶠ i in (U : Filter ι), Meets p (d.road.z i) (d.s i) ε (j i) := by
  let e := Fintype.equivFin κ
  filter_upwards [h.joint he (fun i => j i ∘ e.symm)] with i hi
  obtain ⟨v,hv,hc,hm⟩ := hi
  exact ⟨v,hv,hc,fun k => by simpa using hm (e k)⟩

end XY.Square.Sources
