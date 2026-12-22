module

public import XXZ.Gaussian
public import XXZ.SourceGap

/-!
# Gaussian domination with a transverse pinning field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror

open Finset Matrix

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ} {t K h E s : ℝ} {z : ℂ}
  {ψ φ : Wave (Site L)}


def reward (h : ℝ) (ψ : Wave X) := h * (ev ψ (XY.transverse X)).re

theorem reward_eq (h : ℝ) (ψ : Wave X) : reward h ψ = 2*h * ∑ x, px ψ x := by
  rw [reward,transverse_ev]
  have he (x : X) : (ev ψ (ladder x false)).re = px ψ x := by
    rw [← Complex.conj_re (ev ψ _),← ev_adjoint,ladder_adj]
    rfl
  simp only [he]
  ring

theorem reward_ref (hp : Even (L+3)) (h : ℝ) (a : Bool) (u : Site L) (ψ : Wave (Site L)) :
    let d := line hp a u
    reward h (d.first ψ) + reward h (d.second ψ) = 2 * reward h ψ := by
  let d := line hp a u
  let f := flip a u
  have hi (i) : f (d.l i) = d.r i := rfl
  have hj (i) : f (d.r i) = d.l i := flip_sq _ _ _
  let g (x : Site L) := px (d.first ψ) x + px (d.second ψ) x - 2 * px ψ x
  have hc (x : Site L) : g x + g (f x) = 0 := by
    obtain ⟨i,hi'|hi'⟩ := d.all x <;> subst x <;>
      simp only [g,hi,hj,d.px_l,d.px_r,Cut.pack_first,Cut.pack_second,cross_left',
        cross_right',cross_left,cross_right] <;> ring
  have he : ∑ x, (g x + g (f x)) = 0 := by simp only [hc,sum_const_zero]
  have hr : ∑ x, g (f x) = ∑ x, g x := Equiv.sum_comp (flip_sq a u).toPerm g
  rw [sum_add_distrib,hr] at he
  have hg : ∑ x, g x = 0 := by linarith
  simp only [g,sum_sub_distrib,sum_add_distrib,← mul_sum] at hg
  change reward h (d.first ψ) + reward h (d.second ψ) = _
  simp only [reward_eq]
  linarith only [congrArg (fun y => 2*h * y) hg]

theorem gap_reward (t K h E : ℝ) (hm : mass ψ = 1) :
    (ev ψ (gapOp t K (2*K) h E L)).re =
      total (bare t K) ψ - reward h ψ - (E+K*(volume L/2)) := by
  rw [bare_energy _ _ hm,gap_energy,hm,reward]
  ring

theorem source_gaussian (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ) (hz : z * conj z = 1) (hm : mass φ = 1) :
    total (levy z t K) φ ≤ (ev φ (gapOp t K (2*K) h E L)).re := by
  have hc : Continuous (reward (X := Site L) h) := by
    unfold reward
    have hv := @continuous_ev (Site L) inferInstance
    fun_prop
  obtain ⟨v,hv,hb⟩ := dominate_with hz hp ht hk hc (reward_ref hp h) hm
  have hn := hg.lower v
  rw [gap_reward _ _ _ _ hv] at hn
  have he : total (cost z t K) φ = total (bare t K) φ - total (levy z t K) φ := by
    simp only [total,cost,sum_sub_distrib]
  rw [he] at hb
  rw [gap_reward _ _ _ _ hm]
  linarith

end XY.Square.Mirror
