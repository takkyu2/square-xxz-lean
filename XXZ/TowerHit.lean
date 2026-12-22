module

public import XXZ.TowerJoint

/-!
# Volume-first simultaneous local attainment in a varying family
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
variable {ι : Type} {U : Ultrafilter ι}

def hit (p q : Parameters) (ε : ℝ) {n L : ℕ} (j : Fin n → Site L) :=
  ∃ v : Wave (Site L), mass v = 1 ∧ energy q.1 q.2.1 q.2.2 L v - bottom q L < ε ∧
    ∀ k, magnetization p - ε < 2 * (ev v (ladder (j k) false)).re

namespace Net

variable (q : Net U p)

theorem group_speed (j : (i : ι) → Fin n → Site (q.L i)) :
    speed U q.H (fun i => group (j i)) = n * q.point := by
  have hh := q.whole.sum univ j
  simp only [q.site,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem attain (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (he : 0 < ε)
    (j : (i : ι) → Fin n → Site (q.L i)) :
    ∀ᶠ i in (U : Filter ι), hit p (q.z i) ε (j i) := by
  have hg : Tests U (fun i => group (j i)) n :=
    Eventually.of_forall fun i => group_probe _
  have hp : Tests U (fun i => W (0:Site (q.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  have h₁ := q.whole.tend hg
  have h₂ := (q.whole.order hp).tend_const (show 0 < (n:ℝ)+1 by positivity)
  have hx := h₁.sub (h₂.const_mul (n-1:ℝ))
  change Tendsto _ _ (𝓝 (speed U q.H (fun i => group (j i)) - (n-1:ℝ)*q.point)) at hx
  rw [q.group_speed j] at hx
  have hy := ((stage_small U).mono_right nhdsWithin_le_nhds).mul_const (n:ℝ)
  rw [zero_mul] at hy
  have hh : magnetization p - ε < n*q.point - (n-1:ℝ)*q.point := by
    rw [q.exact_point ht ha]
    linarith
  have hu : ∀ᶠ i in stages U, hit p (q.z i.2) ε (j i.2) := by
    filter_upwards [hx.eventually (lt_mem_nhds hh),hy.eventually (gt_mem_nhds he),
      (stage_late U).eventually q.zone,(stage_small U).eventually self_mem_nhdsWithin] with i hi hi' hz hs
    obtain ⟨v,hv,hb,hk⟩ := joint_trial hz (j i.2) hs
    exact ⟨v,hv,hb.trans_lt hi',fun k => lt_of_lt_of_le hi (hk k)⟩
  rw [stages,eventually_curry_iff] at hu
  exact hu.exists.choose_spec

end Net

end XY.Square.Pin
