module

public import XXZ.SourcesSign
public import XXZ.SourcesExcess

/-!
# Simultaneous limits of weak source moments at moving sites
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
variable {ι : Type} {U : Ultrafilter ι}

structure Regime (U : Ultrafilter ι) (p : Parameters) where
  road : Faint.Road (U : Filter ι) p
  s : ι → ℝ
  pos : ∀ᶠ i in (U : Filter ι), 0 < s i
  zero : Tendsto s U (𝓝 0)
  ht : 0 < p.1
  plane : |p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)

abbrev Marks (d : Regime U p) (κ : Type) := ∀ i, κ → Site (d.road.L i)

def sample (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road) (b : Bool)
    (i : ι) := moment (d.road.z i) (d.s i) (J i) X Y (o i) b

def value (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road) (b : Bool) :=
  limUnder (U : Filter ι) (sample d J X Y o b)

theorem value_limit (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road)
    (b : Bool) : Tendsto (sample d J X Y o b) U (𝓝 (value d J X Y o b)) := by
  let M := sample d J X Y o b
  have h : Metric.closedBall (0:ℂ) 1 ∈ U.map M := by
    change ∀ᶠ i in (U : Filter ι), M i ∈ Metric.closedBall 0 1
    filter_upwards with i
    rw [Metric.mem_closedBall,dist_zero_right]
    exact moment_size ..
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds' _ h
  have he : Tendsto M U (𝓝 v) := hv
  unfold value
  rw [he.limUnder_eq]
  exact he

theorem value_adj (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road) :
    value d J X Y o true = conj (value d J X Y o false) := by
  apply tendsto_nhds_unique (value_limit d J X Y o true)
  exact (Complex.continuous_conj.continuousAt.tendsto.comp
    (value_limit d J X Y o false)).congr (fun _ => (moment_adj ..).symm)

theorem vanishing (d : Regime U p) (X Y : κ → ℝ) :
    Tendsto (fun i => 2*amplitude (d.s i) X Y) U (𝓝 0) := by
  simpa only [amplitude,zero_mul,mul_zero] using
    ((d.zero.mul ((d.zero.mul_const 2).add_const (allowance X Y))).const_mul 2)

end XY.Square.Sources
