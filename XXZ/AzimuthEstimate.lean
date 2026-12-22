module

public import XXZ.AzimuthSchedule

/-!
# Stretched logarithmic comparison of consecutive polynomial directions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  refine down_limit.comp (f:=fun k : ℕ => k^6/16) (tendsto_atTop.2 ?_)
  intro n
  filter_upwards [big,eventually_ge_atTop (16*n)] with k hk he
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by rw [mul_comm]; exact he.trans hk.many)

theorem step_limit : Tendsto step atTop (𝓝 0) := by
  refine down_limit.comp (f:=fun k : ℕ => k^10/16+1) (tendsto_atTop.2 ?_)
  intro n
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (16*n)] with k hk he
  change _ ≤ k^10/16+1
  have h : k ≤ k^10 := le_self_pow₀ hk (by decide)
  omega

def Good (q : Parameters) (k L : ℕ) (h : ℝ) :=
  ∀ E ψ, FieldGround q.1 q.2.1 q.2.2 h E L ψ →
    len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 2*tail k

theorem estimate (hp : p ∈ Drive.regular) :
    ∀ᶠ k in atTop, ∀ᶠ q in 𝓝 p, Zone q.1 q.2.1 → ∀ᶠ L in atTop,
      ∀ᶠ h in 𝓝[>] (0:ℝ), Good q k L h := by
  have hc := light hp
  obtain ⟨⟨ht,hk⟩,hm⟩ := hp
  have ha : 0 < Cloud.level p := by unfold Cloud.level; positivity
  let e := Cloud.level p/8
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := by unfold e; linarith only [Cloud.level_le p]
  obtain ⟨δ,R₀,hδ,H⟩ := Cloud.ready ht hk 31 he he'
  have hq : ∀ᶠ q in 𝓝 p, Cloud.fee q/q.1 ≤ Cloud.fee p/p.1+1 := by
    have h₁ : ContinuousAt (fun q : Parameters => Cloud.fee q/q.1) p := by
      unfold Cloud.fee magnitude
      fun_prop (disch := exact ht.ne')
    exact h₁.tendsto.eventually (ge_mem_nhds (by linarith))
  have h₂ := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [big,(tendsto_add_atTop_nat 1).eventually hc,
    (size_limit.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop R₀),
    h₂.eventually (eventually_ge_atTop (Cloud.fee p+1)),
    h₂.eventually (eventually_ge_atTop (Cloud.fee p/p.1+1)),
    step_limit.eventually (ge_mem_nhds (show 0 < e^2/100 by positivity)),
    tail_limit.eventually (ge_mem_nhds he),
    down_limit.eventually (gt_mem_nhds hδ)] with k hd hl hR hf hf' hs hr hj
  obtain ⟨b,N,hb,hN⟩ := H (step k) (down_pos _) hs (size (k+1)) hR
    (hd.price_small.trans_lt hj) (hd.ample hf (Nat.le_succ _))
  filter_upwards [Metric.ball_mem_nhds p hb,hq,hl] with q hq hq' hq'' hz
  filter_upwards [eventually_ge_atTop N,hq'' hz] with L hL hL'
  obtain ⟨hw,hh⟩ := hN q hq hz L hL
  filter_upwards [Deletion.late hw.pos L,hL'] with h hh₁ hh₂
  intro E ψ hg
  exact hd.compare hw (hh.trans hf) (hq'.trans hf') hz.pos hh₁.2.1 hh₁.2.2
    (by unfold e; linarith) (by unfold e at hr; linarith) hg (hh₂ E ψ hg)

end XY.Square.Azimuth
