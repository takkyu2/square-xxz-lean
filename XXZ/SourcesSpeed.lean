module

public import XXZ.SourcesScale

/-!
# One moving optimal trial determines the joint moving source tangent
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

def origin (d : Regime U p) := speed U (scaled d) (fun _ => W 0)

theorem group_origin (d : Regime U p) (J : Marks d (Fin n)) :
    speed U (scaled d) (fun i => group (J i)) = n*origin d := by
  have he (j : Faint.Pts d.road) : speed U (scaled d) (fun i => W (j i)) = origin d := by
    have ht (j : Faint.Pts d.road) : Tests U (fun i => W (j i)) 1 :=
      Eventually.of_forall fun _ => probe_W _
    refine tendsto_nhds_unique ((complete d).tend (ht j))
      (((complete d).tend (ht (fun _ => 0))).congr' ?_)
    filter_upwards [(stage_late U).eventually d.road.zone,(stage_late U).eventually d.pos,
      (stage_small U).eventually self_mem_nhdsWithin] with i hi hs hx
    rw [scaled,scaled_rate hi hs (probe_W _).herm,scaled_rate hi hs (probe_W _).herm]
    exact rate_site hi (mul_pos hs hx) _ _
  have hh := (complete d).sum univ J
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem Polarized.rate (h : Polarized p q s ε L) (hz : Zone q.1 q.2.1)
    (hs : 0 < s) (hx : 0 < x) :
    magnetization p - ε - s/x ≤ Pin.rate (((s⁻¹:ℝ):ℂ) • Pin.gen q L) (W 0) x := by
  rw [scaled_rate hz hs (probe_W _).herm]
  obtain ⟨v,hv,hc,hm⟩ := h
  rw [Faint.cost_eq,hv,mul_one] at hc
  apply le_trans _ (point_rate hz (mul_pos hs hx) hv 0)
  have h₁ : -(s/x) ≤ (bottom q L - energy q.1 q.2.1 q.2.2 L v)/(s*x) := by
    rw [le_div_iff₀ (by positivity),mul_comm s,neg_mul,← mul_assoc,div_mul_cancel₀ _ hx.ne']
    linarith only [hc]
  linarith only [h₁,hm,Complex.re_le_norm (ev v (ladder 0 false))]

theorem Prepared.origin_le (h : Prepared d) : magnetization p ≤ origin d := by
  have hp : Tests U (fun i => W (0:Site (d.road.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  by_contra! he
  let e := (magnetization p - origin d)/3
  have he' : 0 < e := by unfold e; linarith
  obtain ⟨s,hs,hb⟩ := ((complete d).order hp).below
    (show origin d < origin d + e by linarith)
  have hh := (d.zero.div_const s).eventually (gt_mem_nhds
    (show (0:ℝ)/s < e by rwa [zero_div]))
  obtain ⟨i,⟨⟨hi,hz⟩,hp⟩,hu,hv⟩ := ((((h e he').and d.road.zone).and d.pos).and (hh.and hb)).exists
  have ht := (hi.rate hz hp hs).trans_lt hv
  unfold e at ht hu
  linarith only [ht,hu]

end XY.Square.Sources
