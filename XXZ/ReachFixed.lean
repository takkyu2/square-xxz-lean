module

public import XXZ.ReachLimit
public import XXZ.EnergyCross

/-!
# Continuity of the selected finite-box state at strictly positive source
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

variable {φ : Wave (Site L)}

def score (h : ℝ) (p : Parameters) (v : Wave (Site L)) :=
  energy p.1 p.2.1 p.2.2 L v - h*(ev v (XY.transverse (Site L))).re

theorem score_eq (hg : FieldGround t K μ h E L ψ) : score h (t,K,μ) ψ = E := by
  have he := gap_energy t K μ h E ψ
  rw [hg.ev_zero,Complex.zero_re,hg.unit,mul_one] at he
  exact (sub_eq_zero.mp he.symm)

theorem score_le (hg : FieldGround t K μ h E L ψ) (hu : mass φ = 1) :
    score h (t,K,μ) ψ ≤ score h (t,K,μ) φ := by
  have he := hg.lower φ
  rw [gap_energy,hu,mul_one] at he
  rw [score_eq hg]
  exact sub_nonneg.mp he

theorem same (hr : Zone t K) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (hu : mass φ = 1) (he : score h (t,K,μ) φ ≤ score h (t,K,μ) ψ) :
    inBox L φ = inBox L ψ := by
  have hl := hg.gap hr.pos.le hr.bound hh φ
  rw [gap_energy,hu,mul_one] at hl
  rw [score_eq hg] at he
  obtain ⟨c,w,hv,hb,hm⟩ := Profile.perpendicular hg.unit φ
  have ha : br ψ φ = c := by rw [hv,br_add,br_smul,hb,br_self,hg.unit]; simp
  rw [ha] at hl
  have hi : 1 ≤ ‖c‖^2 := by
    have hh' : 2*h*(1-‖c‖^2) ≤ 0 := hl.trans (sub_nonpos.mpr he)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh' (by positivity))
  have hn : ‖c‖^2 = 1 := le_antisymm (by linarith [mass_nonneg w]) hi
  have hz : w = 0 := by
    funext x
    have hx : ‖w x‖^2 ≤ mass w :=
      single_le_sum (f:=fun x => ‖w x‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
    exact norm_eq_zero.mp (by nlinarith only [hx,hm,hu,hn,sq_nonneg ‖w x‖])
  rw [hv,hz,add_zero]
  funext u
  simp only [inBox,pureMoments,ev_scale,hn,one_smul]

theorem continuous_score (L : ℕ) (h : ℝ) :
    Continuous (fun x : Parameters × Wave (Site L) => score h x.1 x.2) := by
  have hc (B : Op (Site L)) : Continuous (fun x : Parameters × Wave (Site L) => ev x.2 B) :=
    (continuous_ev _).comp continuous_snd
  simp only [score,energy,hamiltonian,ev_add,ev_sub,ev_smul,ev_sum]
  fun_prop

theorem fixed_limit {z : ℕ → Parameters} {v : ℕ → Wave (Site L)}
    (hr : Zone p.1 p.2.1) (hh : 0 < h)
    (hg : FieldGround p.1 p.2.1 p.2.2 h E L ψ)
    (hf : ∀ i, ∃ e, FieldGround (z i).1 (z i).2.1 (z i).2.2 h e L (v i))
    (he : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun i => inBox L (v i)) atTop (𝓝 (inBox L ψ)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  choose e hE using hf
  obtain ⟨φ,hφ,m,hm,ht⟩ := (unit_compact (Site L)).tendsto_subseq
    (x := fun i => v (u i)) (fun i => (hE _).unit)
  have hs := he.comp (hu.comp hm.tendsto_atTop)
  have hn := le_of_tendsto_of_tendsto
    (((continuous_score L h).tendsto _).comp (hs.prodMk_nhds ht))
    (((continuous_score L h).tendsto _).comp (hs.prodMk_nhds (tendsto_const_nhds (x:=ψ))))
    (Eventually.of_forall fun i => score_le (hE (u (m i))) hg.unit)
  rw [← same hr hh hg hφ hn]
  exact ⟨m,tendsto_pi_nhds.mpr (fun w => ((continuous_ev _).tendsto _).comp ht)⟩

end XY.Square.Reach
