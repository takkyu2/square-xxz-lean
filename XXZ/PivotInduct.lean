module

public import XXZ.PivotRecover

/-!
# Closing the induction before taking the limit in the couplings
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

def Active (p q : Parameters) (k d : ℕ) (ε : ℝ) :=
  ∀ᶠ L in atTop, ∀ ψ, Ground q.1 q.2.1 q.2.2 L ψ → Holds p ψ k d ε

theorem assemble (hq : q ∈ Drive.qualified) (hne : dist q p < ε) (hε : 0 < ε)
    (he : ε ≤ magnetization p) (hd : magnetization p ≤ d*(ε/2))
    (hk : Big k) (hl : d ≤ k) (hf : Cloud.fee q ≤ 2^k) (ha : Active p q k d ε) :
    ∀ᶠ L in atTop, Radius.Frame p q (focus k) ε L := by
  unfold Active at ha
  filter_upwards [ha,eventually_ge_atTop (Azimuth.size k),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with L hL hL' he'
  obtain ⟨ψ,N,hg,hc⟩ := sector_ground q.1 q.2.1 q.2.2 L
  refine ⟨hne,he',Drive.zone_of hq,excite hε he hd hc hg.1 ?_ (affordable hk hl hL' hf hg)⟩
  intro i hi
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (down_pos _).le)).trans
    (hL ψ hg i hi)

theorem propagate (hq : q ∈ Drive.qualified) (hk : Big k) (hd : d ≤ k)
    (ha : Active p q k d ε) (hm : ∀ᶠ L in atTop, Radius.Frame p q (focus k) δ L →
      ∀ᶠ s in 𝓝[>] (0:ℝ), Good q k L s)
    (hF : ∀ᶠ L in atTop, Radius.Frame p q (focus k) δ L) : Active p q (k+1) d ε := by
  have hh := Pivot.recover hq (k:=k) ((hm.and hF).mono fun _ h => h.1 h.2)
  unfold Active at ha ⊢
  filter_upwards [ha,hh,eventually_ge_atTop (Azimuth.size (k+1))] with L hL he hl ψ hg
  exact advance hk hl hd hg.1 (he ψ hg) (hL ψ hg)

theorem iteration (hp : p ∈ Drive.regular) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, q ∈ Drive.qualified → ∀ᶠ k in atTop, ∀ᶠ L in atTop,
      Sources.Polarized p q (focus k) ε L := by
  obtain ⟨δ,hδ,hh⟩ := Azimuth.moving hp
  let r := min ε (min δ (magnetization p))
  have hr : 0 < r := lt_min hε (lt_min hδ hp.2)
  have hr₁ : r ≤ magnetization p := (min_le_right ..).trans (min_le_right ..)
  have hr₂ : r ≤ δ := (min_le_right ..).trans (min_le_left ..)
  obtain ⟨d,hd⟩ := exists_nat_ge (magnetization p/(r/2))
  have hd' := (div_le_iff₀ (half_pos hr)).mp hd
  have hf : Continuous Cloud.fee := by unfold Cloud.fee XY.Square.Near.magnitude; fun_prop
  have h₁ : ∀ᶠ q in 𝓝 p, Cloud.fee q ≤ Cloud.fee p+1 :=
    (hf.tendsto p).eventually (ge_mem_nhds (by linarith))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (big.and (hh.and ((eventually_ge_atTop d).and
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
      (eventually_ge_atTop (Cloud.fee p+1))))))
  obtain ⟨k,hk,hs⟩ := ((eventually_ge_atTop n).and (start hp hr d)).exists
  filter_upwards [Metric.ball_mem_nhds p hr,h₁,hs] with q hne hq hf' hq'
  have step (m) (hm : k ≤ m) (ha : Active p q m d r) :=
    assemble hq' hne hr hr₁ hd' (hn m (hk.trans hm)).1 (hn m (hk.trans hm)).2.2.1
      (hq.trans (hn m (hk.trans hm)).2.2.2) ha
  have hA (m) (hm : k ≤ m) : Active p q m d r := by
    induction m,hm using Nat.le_induction with
    | base => exact hf' hq'
    | succ m hm ih =>
      obtain ⟨hb,hc,hl,-⟩ := hn m (hk.trans hm)
      exact propagate hq' hb hl ih (hc q)
        ((step m hm ih).mono fun _ he => he.relax hr₂ (down_pos _) le_rfl)
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (step m hm (hA m hm)).mono fun _ he =>
    (he.relax (min_le_left ..) (down_pos _) le_rfl).trial

end XY.Square.Pivot
