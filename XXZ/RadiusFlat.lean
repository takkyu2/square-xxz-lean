module

public import XXZ.RadiusTilt
public import XXZ.RibbonGain

/-!
# Holomorphic exclusion of every remaining nonlinear dipole gain
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}
variable {l : Path p} {w : Index → Cell} {R : ℕ → ℕ}

def limitValue (l : Path p) (w : Index → Cell) (t : ℝ) :=
  (2 + Network.signal l.env (marks l.env w) t 1) * magnetization p

theorem limit_tends (l : Path p) (w : Index → Cell) (t : ℝ) :
    Tendsto (fun i => probe (l.z i) (l.s i) (l.L i) (w i) t) outer
      (𝓝 (limitValue l w t)) :=
  probe_one l.env l.domain.mag w t

theorem limit_lift (l : Path p) (w : Index → Cell) :
    Ribbon.Lift Ribbon.band (limitValue l w) := by
  refine Ribbon.lift_closed (l:=(outer : Filter Index))
    (A:=fun i => probe (l.z i) (l.s i) (l.L i) (w i))
    Ribbon.band_open ?_ (B:=fun x => 4+2*|x|) (by fun_prop) ?_ (limit_tends l w)
  · filter_upwards with i
    rw [show probe (l.z i) (l.s i) (l.L i) (w i) =
        (Aim.pins 0 (w i) (l.L i) 0).value (l.z i) (l.s i)⁻¹ from
        funext (probe_eq (l.zone i) (l.pos i) _ _)]
    exact Aim.value_lift (l.zone i) (inv_nonneg.mpr (l.pos _).le) _
  filter_upwards with i t
  rw [probe_eq (l.zone i) (l.pos i)]
  exact Aim.value_bound (l.zone i) (inv_nonneg.mpr (l.pos _).le) _ _

theorem limit_min (l : Path p) (w : Index → Cell) (t : ℝ) :
    limitValue l w 0 ≤ limitValue l w t := by
  refine le_of_tendsto_of_tendsto (limit_tends ..) (limit_tends ..) ?_
  filter_upwards with i
  rw [probe_eq (l.zone i) (l.pos i),probe_eq (l.zone i) (l.pos i)]
  exact Aim.value_min (l.zone i) (inv_nonneg.mpr (l.pos _).le) _ _

theorem limit_zero (l : Path p) (w : Index → Cell) :
    limitValue l w 0 = 2 * magnetization p := by
  simp only [limitValue,Network.signal,Network.gain,zero_smul,
    l.prepared.price _ l.domain.mag (Network.uniform zero_lt_one),sub_self,add_zero]

theorem flat (h : Tendsto (fun j => budget m (l.s j) (R j)) atTop (𝓝 0))
    (hw : ∀ i, Reach.span (w i) ≤ R i) (t : ℝ) :
    limitValue l w t = 2 * magnetization p := by
  rw [← limit_zero l w]
  apply le_antisymm _ (limit_min ..)
  by_contra! hh
  obtain ⟨a,ha,hu⟩ := Ribbon.gain (limit_lift l w) (limit_min l w) hh
  have hm := l.domain.mag
  let c := min (1/16) (a/(2*magnetization p))
  have hc : 0 < c := by unfold c; positivity
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, Network.Test p t c := by
    have hs : Tendsto (fun t => 8*Network.error p*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a:=(0:ℝ)) (s:=Set.Ioi 0))).const_mul (8*Network.error p)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2)),hs.eventually (ge_mem_nhds hc)] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,hc,min_le_left ..,h₃⟩
  obtain ⟨x,hx,hg⟩ := (ht.and hu).exists
  rw [limit_zero,limitValue] at hg
  have hh := l.upper h hw hx
  have he := (le_div_iff₀ (by positivity : 0 < 2*magnetization p)).mp
    (show c ≤ a/(2*magnetization p) from min_le_right ..)
  linarith only [hg,mul_le_mul_of_nonneg_right hh hm.le,
    mul_le_mul_of_nonneg_right he (sq_nonneg x),show 0 < a*x^2 by have := hx.pos; positivity]

end XY.Square.Radius
