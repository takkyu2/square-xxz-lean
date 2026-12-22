module

public import XXZ.SourcesLinear

/-!
# Normalized price of a finite collection of infinitesimal pins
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
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

def score (p : Parameters) (s : ℝ) (P : κ → Site L) (X Y : κ → ℝ) :=
  Pin.peak (generator p s P X Y) / s

def billAt (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (i : ι) :=
  score (d.road.z i) (d.s i) (J i) X Y

def price (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) :=
  limUnder (U : Filter ι) (billAt d J X Y) / magnetization p

theorem score_bound (hp : Zone p.1 p.2.1) (hs : 0 < s) (P : κ → Site L) (X Y : κ → ℝ) :
    |score p s P X Y| ≤ s*2+allowance X Y := by
  rw [score,abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm]
  exact peak_bound hp hs.le P X Y

theorem bill_limit (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) :
    Tendsto (billAt d J X Y) U (𝓝 (limUnder (U : Filter ι) (billAt d J X Y))) := by
  have h : Metric.closedBall (0:ℝ) (2+allowance X Y) ∈ U.map (billAt d J X Y) := by
    change ∀ᶠ i in (U : Filter ι), billAt d J X Y i ∈ Metric.closedBall 0 (2+allowance X Y)
    filter_upwards [d.pos,d.road.zone,d.zero.eventually (ge_mem_nhds zero_lt_one)]
      with i hs hz hi
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact (score_bound hz hs (J i) X Y).trans (by linarith [show d.s i ≤ 1 from hi])
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℝ) _).ultrafilter_le_nhds' _ h
  have he : Tendsto (billAt d J X Y) U (𝓝 a) := ha
  rw [he.limUnder_eq]
  exact he

theorem price_limit (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) :
    Tendsto (fun i => billAt d J X Y i / magnetization p) U (𝓝 (price d J X Y)) :=
  (bill_limit d J X Y).div_const _

theorem price_eq (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ)
    (hm : 0 < magnetization p) :
    Tendsto (billAt d J X Y) U (𝓝 (price d J X Y * magnetization p)) := by
  rw [price,div_mul_cancel₀ _ hm.ne']
  exact bill_limit ..

end XY.Square.Sources
