module

public import XXZ.GaugeRest

/-!
# Two-sided local estimates on the vacuum-subtracted matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

theorem Both.sub {A C : Mat ι} {a c : ℝ} (h : Both A a) (k : Both C c) :
    Both (A-C) (a+c) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add h.1 k.1),?_⟩
  rw [transpose_sub]
  exact (norm_sub_le _ _).trans (add_le_add h.2 k.2)

theorem Both.mono {A : Mat ι} {a c : ℝ} (h : Both A a) (hc : a ≤ c) :
    Both A c := ⟨h.1.trans hc,h.2.trans hc⟩

theorem Both.entry {A : Mat ι} {a : ℝ} (h : Both A a) (F) :
    ∑ J, ‖A F J‖ ≤ a := (row_le _ F).trans h.1

theorem Both.back {A : Mat ι} {a : ℝ} (h : Both A a) (F) :
    ∑ J, ‖A J F‖ ≤ a := (row_le Aᵀ F).trans h.2

theorem Gauge.lift (g : Gauge D w p B) (e : ι) (M : Mat ι) :
    Both (adjusted g e (liftRow M)) (2 * ‖adjusted g e M‖) := by
  rw [liftRow,map_sum]
  have hi (F A : Index ι) :
      anchor w D e (A ∪ F) ≤ anchor w D e A * anchor w D e F := by
    have he : e ∈ reach D e := mem_insert_self ..
    have ht := g.glue (mem_union_right A he) (mem_union_right F he)
    rw [show (A ∪ reach D e) ∪ (F ∪ reach D e) = (A ∪ F) ∪ reach D e by
      ext; simp only [mem_union]; tauto] at ht
    exact ht
  have hb (F : Index ι) :
      Both (adjusted g e (M ∅ F • create F)) (‖M ∅ F‖ * anchor w D e F) := by
    rw [map_smul]
    exact (weighted_cr (g.anchor_pos e) (g.anchor_pos e F).le (hi F)).smul _
  refine (Both.sum (fun F _ => hb F)).mono ?_
  refine le_trans ?_ (mul_le_mul (g.anchor_start e |>.trans g.two)
    (row_le (adjusted g e M) ∅) (by positivity) (by norm_num))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro F _
  rw [adjusted,scaled,mul_left_comm,mul_div_cancel₀ _ (g.anchor_pos ..).ne']

theorem Gauge.take_part (g : Gauge D w p B) (e : ι) {M : Mat ι} {a : ℝ}
    (ha : Both (adjusted g e M) a) : Both (adjusted g e (part M)) (3*a) := by
  rw [part,map_sub]
  exact (ha.sub (g.lift e M)).mono (by linarith [ha.1])

theorem Gauge.base_cost (g : Gauge D w p B) (e : ι) :
    Both (adjusted g e (base D e)) 3 := by
  simpa only [mul_one,base] using g.take_part e (g.step e)

theorem Gauge.err_cost (g : Gauge D w p B) {u : ℝ} (hu : u ≤ 1/128) (e : ι)
    (hc : loadAt (paid w v) D e ≤ 32*u) : Both (adjusted g e (error D v e)) (384*u) :=
  (g.take_part e (g.move_diff e (hc.trans (by linarith)))).mono (by linarith)

end XY.Square.Walls
