module

public import XXZ.TowerPoint

/-!
# One joint trial for arbitrary moving sites, with an explicit total-energy control
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

def group (j : Fin n → Site L) := ∑ k, W (j k)

theorem group_probe (j : Fin n → Site L) : Probe (group j) n := by
  simpa only [group,card_univ,Fintype.card_fin] using probe_sum univ j

theorem joint_trial (hp : Zone p.1 p.2.1) (j : Fin n → Site L) (hs : 0 < s) :
    ∃ v : Wave (Site L), mass v = 1 ∧ energy p.1 p.2.1 p.2.2 L v - bottom p L ≤ s*n ∧
      ∀ k, rate (gen p L) (group j) s - ((n:ℝ)-1)*rate (gen p L) (W 0) (s*(n+1)) ≤
        2 * (ev v (ladder (j k) false)).re := by
  have ht := gen_base hp L
  have hg := group_probe j
  obtain ⟨v,hv,he⟩ := rate_at ht hg hs
  refine ⟨Ray.quarter v,(quarter_norm _).trans hv,?_,?_⟩
  · have hz := (rate_mem ht hg hs).1
    rw [he,gen_ev p hv] at hz
    rw [quarter_energy]
    have hl : -(ev v (group j)).re ≤ (bottom p L - energy p.1 p.2.1 p.2.2 L v)/s :=
      by linarith only [hz]
    linarith only [(le_div_iff₀ hs).mp hl,mul_le_mul_of_nonneg_left (abs_le.mp (hg.size _ hv)).2 hs.le]
  let b := rate (gen p L) (W 0) (s*(n+1))
  let g (i : Fin n) := (ev v (gen p L)).re / (s*(n+1)) + (ev v (W (j i))).re
  have hu (i : Fin n) : g i ≤ b :=
    (rate_ge ht (probe_W (j i)) (by positivity : 0 < s*(n+1)) hv).trans_eq
      (rate_site hp (by positivity) (j i) 0)
  have hl : rate (gen p L) (group j) s ≤ ∑ i, g i := by
    rw [he]
    simp only [g,group,ev_sum,Complex.re_sum,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    apply add_le_add_left
    field_simp
    linarith only [ht.nonpos hv]
  intro k
  have hm := single_le_sum (f:=fun i => b - g i) (fun i _ => sub_nonneg.mpr (hu i)) (mem_univ k)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have hv' : g k ≤ 2 * (ev (Ray.quarter v) (ladder (j k) false)).re := by
    unfold g
    apply (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (ht.nonpos hv) (by positivity))).trans
    rw [← quarter_ev,pauliX,← show (ladder (j k) false)ᴴ = ladder (j k) true from ladder_adj ..,
      ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,two_mul]
  change rate _ _ _ - _ * b ≤ _
  linarith only [hl,hm,hv']

end XY.Square.Pin
