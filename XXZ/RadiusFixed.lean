module

public import XXZ.RadiusProbe
public import XXZ.ReachSpan

/-!
# The fixed-displacement anchor for a first violation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}

theorem fixed_signal (d : Regime U p) (hm : 0 < magnetization p) (v : Cell) (t : ℝ) :
    Network.signal d (marks d (fun _ => v)) t 1 ≤ 0 := by
  let J := marks d (fun _ => v)
  let X := fun _ : Bool => (1:ℝ)
  let Y := t • dip 1
  have hu := price_upper d J hm X Y
  have hb (i) : Sources.longitudinal d J X Y i ≤ 1 := by
    nlinarith [unit_bound d J X Y i,sq_nonneg (Sources.transverse d J X Y i)]
  have he : Sources.transverse d J X Y true = Sources.transverse d J X Y false := by
    have ho : (fun i => J i true) = offset d (fun i => J i false) v := by
      funext i
      simp [J,marks,ends,offset,Tether.shiftSite]
    rw [Sources.transverse,Sources.transverse,ho,value_move]
  have hh : fee d J X Y X Y ≤ 2 := by
    rw [fee,Fintype.sum_bool,he]
    have hY : Y true = t ∧ Y false = -t := by simp [Y,dip]
    rw [hY.1,hY.2,show X true = 1 from rfl]
    linarith only [hb true,hb false]
  change Network.gain d J X Y ≤ 0
  rw [Network.gain,sub_nonpos]
  exact (hu.trans hh).trans (by norm_num [X,Fintype.sum_bool])

def threshold (p : Parameters) (t c : ℝ) := (2+c*t^2)*magnetization p

theorem fixed_bound (d : Regime U p) (hm : 0 < magnetization p)
    (ht : Network.Test p t c) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ v ∈ {x : Cell | Reach.span x < n},
      probe (d.road.z i) (d.s i) (d.road.L i) v t < threshold p t c := by
  refine (eventually_all_finite (Reach.finite_span n)).mpr fun v _ =>
    (probe_one d hm (fun _ => v) t).eventually (gt_mem_nhds ?_)
  apply mul_lt_mul_of_pos_right _ hm
  apply add_lt_add_right
  exact (fixed_signal d hm v t).trans_lt (by have := ht.gap; have := ht.pos; positivity)

theorem escapes (d : Regime U p) (hm : 0 < magnetization p) (ht : Network.Test p t c)
    {w : ι → Cell}
    (hw : ∀ᶠ i in (U : Filter ι),
      threshold p t c ≤ probe (d.road.z i) (d.s i) (d.road.L i) (w i) t) :
    Tendsto (fun i => Reach.span (w i)) U atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [hw,fixed_bound d hm ht n] with i hi hx
  exact le_of_not_gt fun hh => hi.not_gt (hx _ hh)

end XY.Square.Radius
