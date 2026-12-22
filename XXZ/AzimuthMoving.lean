module

public import XXZ.AzimuthLight

/-!
# Uniform tolerance for comparing consecutive polynomial directions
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

theorem moving (hp : p ∈ Drive.regular) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ q, ∀ᶠ L in atTop,
    Radius.Frame p q (focus k) δ L → ∀ᶠ h in 𝓝[>] (0:ℝ), Good q k L h := by
  obtain ⟨r,hr₀,hc⟩ := focused_light hp
  have ht := hp.1.1
  have hm := hp.2
  have ha : 0 < Cloud.level p := by unfold Cloud.level; positivity
  let e := Cloud.level p/8
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := by unfold e; linarith only [Cloud.level_le p]
  obtain ⟨δ,R₀,hδ,H⟩ := Cloud.moving hp 31 he he'
  have hq : ∀ᶠ q in 𝓝 p, Cloud.fee q/q.1 ≤ Cloud.fee p/p.1+1 := by
    have h₁ : ContinuousAt (fun q : Parameters => Cloud.fee q/q.1) p := by
      unfold Cloud.fee magnitude
      fun_prop (disch := exact ht.ne')
    exact h₁.tendsto.eventually (ge_mem_nhds (by linarith))
  have h₂ := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hq
  refine ⟨min (min δ r) b,lt_min (lt_min hδ hr₀) hb,?_⟩
  filter_upwards [big,hc,
    (size_limit.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop R₀),
    h₂.eventually (eventually_ge_atTop (Cloud.fee p+1)),
    h₂.eventually (eventually_ge_atTop (Cloud.fee p/p.1+1)),
    step_limit.eventually (ge_mem_nhds (show 0 < e^2/100 by positivity)),
    tail_limit.eventually (ge_mem_nhds he),
    down_limit.eventually (gt_mem_nhds hδ)] with k hd hl hR hf hf' hs hr hj
  have hN := H (step k) (down_pos _) hs (size (k+1)) hR
    (hd.price_small.trans_lt hj) (hd.ample hf (Nat.le_succ _))
  intro q
  filter_upwards [eventually_ge_atTop (size (k+1)),hl q] with L hL hL' hF
  have hz := hF.zone
  have hq' : Cloud.fee q/q.1 ≤ Cloud.fee p/p.1+1 :=
    hb' (Metric.mem_ball.mpr (hF.near.trans_le (min_le_right ..)))
  obtain ⟨hw,hh⟩ := hN q L hL (hF.relax ((min_le_left ..).trans (min_le_left ..)) (down_pos _) hd.step_le)
  have hL' := hL' (hF.relax ((min_le_left ..).trans (min_le_right ..)) (down_pos _) le_rfl)
  filter_upwards [Deletion.late hw.pos L,hL'] with h hh₁ hh₂
  intro E ψ hg
  exact hd.compare hw (hh.trans hf) (hq'.trans hf') hz.pos hh₁.2.1 hh₁.2.2
    (by unfold e; linarith) (by unfold e at hr; linarith) hg (hh₂ E ψ hg)

end XY.Square.Azimuth
