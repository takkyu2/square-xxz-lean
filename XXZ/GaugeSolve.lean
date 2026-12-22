module

public import XXZ.GaugeSource

/-!
# A weighted estimate on the exact vacuum equation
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

theorem Gauge.anchor_start (g : Gauge D w p B) (e : ι) :
    anchor w D e ∅ ≤ p := by rw [anchor,empty_union]; exact g.cap e

theorem Gauge.first_row (g : Gauge D w p B) (e : ι) (M : Mat ι) :
    ∑ F, ‖M ∅ F‖ * w F ≤ p * ‖adjusted g e M‖ := by
  have hp : 0 < p := zero_lt_one.trans_le g.half
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_le _ ∅) hp.le)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro F _
  rw [adjusted,scaled,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← mul_div_assoc,le_div_iff₀ (g.anchor_pos ..),mul_comm]
  exact mul_le_mul (g.anchor_start _) (g.mono subset_union_left) (g.pos _).le hp.le

theorem Gauge.preserve (g : Gauge D w p B) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/128)
    (hv : Tame D v) (hc : amount (paid w v) ≤ (Fintype.card ι:ℝ)*(4*a)) :
    amount (paid w (update D a v)) ≤ (Fintype.card ι:ℝ)*(4*a) := by
  have he (e : ι) : ∑ F, ‖move D v e ∅ F‖ * w F ≤ 4 := by
    have hs := ((g.source e v).1.trans (g.local_budget hv.inv hc e))
    have ht : ‖adjusted g e (move D v e)‖ ≤ 2 := by
      rw [g.adjusted_move]
      exact cost (by linarith) (g.step e).1
    exact (g.first_row e _).trans ((mul_le_mul g.two ht (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  have hx (F : Index ι) : ‖paid w (update D a v) F‖ ≤ a * ∑ e, ‖move D v e ∅ F‖ * w F := by
    rw [paid,update,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (g.pos F).le,mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
      (g.pos _).le) ha.le
  refine (sum_le_sum (fun F _ => hx F)).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => he e)) ha.le).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Gauge.solution (g : Gauge D w p B) {h t : ℝ} (ht : 0 < t) (hk : 128*t ≤ h) :
    ∃ v, Solution D h t v ∧ ∀ e, loadAt (paid w v) D e ≤ 32 * (t/h) := by
  have hh : 0 < h := by linarith
  have ha := div_pos ht hh
  have hu : t/h ≤ 1/128 := by rw [div_le_iff₀ hh]; linarith
  let P := fun v : Coeff ι => amount (paid w v) ≤ (Fintype.card ι:ℝ)*(4*(t/h))
  have hP : IsClosed {x : Space ι | P x.ofLp} := by
    apply isClosed_le _ continuous_const
    unfold amount paid
    exact continuous_finsetSum _ fun F _ =>
      ((PiLp.continuous_apply _ _ F).mul continuous_const).norm
  have hz : P 0 := by simp [P,amount,paid]; positivity
  obtain ⟨u,hs,he,hc⟩ := solve_in g.reg (a := t/h) (by rw [abs_of_pos ha]; linarith)
    hP hz (fun _ => g.preserve ha hu)
  refine ⟨u,⟨g.reg,ht,by linarith,hs,he⟩,fun e => ?_⟩
  exact (g.local_budget hs.inv hc e).trans_eq (by ring)

end XY.Square.Walls
