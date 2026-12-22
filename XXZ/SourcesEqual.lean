module

public import XXZ.SourcesRegime

/-!
# The real radial bound and equality of all fixed offsets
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

def offset (d : Regime U p) (o : Faint.Pts d.road) (v : Cell) : Faint.Pts d.road :=
  fun i => shiftSite (o i) v

theorem value_size (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road) :
    2 * ‖value d J X Y o false‖ ≤ magnetization p := by
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  obtain ⟨r,N,hr,h⟩ := Pin.supporting d.ht ha
  have hu := ((vanishing d X Y).div_const r).const_add a
  rw [zero_div,add_zero] at hu
  refine ha'.not_ge (le_of_tendsto_of_tendsto ((value_limit d J X Y o false).norm.const_mul 2) hu ?_)
  filter_upwards [d.road.zone,d.pos,d.road.far.eventually (eventually_ge_atTop N),
    d.road.close.eventually (Metric.ball_mem_nhds _ hr)] with i hz hs hN hi
  exact moment_bound hz hs.le (J i) X Y (o i) hr
    (fun _ hv => h _ hi hz.pos hz.bound _ hN _ hv (o i))

theorem value_sign (d : Regime U p) (J : Marks d κ) (X : κ → ℝ) (hy : 0 ≤ Y)
    (o : Faint.Pts d.road) : (value d J X Y o false).im ≤ 0 := by
  apply le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (value_limit d J X Y o false))
  filter_upwards [d.road.zone,d.pos] with i hz hs
  exact moment_sign hz hs.le _ _ hy _

theorem value_equal (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road)
    (v : Cell) : value d J X Y (offset d o v) false = value d J X Y o false := by
  by_contra hh
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
  obtain ⟨ε,he,he'⟩ := exists_between ht
  obtain ⟨r,N,hr,h⟩ := Aim.uniform_phase d.ht d.plane v 0 he
  refine he'.not_ge (le_of_tendsto
    ((value_limit d J X Y (offset d o v) false).sub (value_limit d J X Y o false)).norm ?_)
  filter_upwards [d.road.zone,d.pos,d.road.far.eventually (eventually_ge_atTop N),
    d.road.close.eventually (Metric.ball_mem_nhds p hr),
    (vanishing d X Y).eventually (gt_mem_nhds hr)] with i hz hs hN hi hg
  apply moment_diff hz hs.le (J i) X Y
  intro ψ hv hc
  have hh' := h _ hi hz.pos hz.bound _ hN _ hv (hc.trans_lt hg) (o i)
  rw [project_zero,add_zero] at hh'
  exact hh'.le

theorem value_move (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (o : Faint.Pts d.road)
    (v : Cell) (b : Bool) : value d J X Y (offset d o v) b = value d J X Y o b := by
  cases b
  · exact value_equal ..
  rw [value_adj,value_adj,value_equal]

end XY.Square.Sources
