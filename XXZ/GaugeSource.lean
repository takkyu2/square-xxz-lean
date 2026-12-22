module

public import XXZ.GaugeSingle

/-!
# Local bounds for a weighted sum of creation matrices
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

def anchor (w : Index ι → ℝ) (D : ι → Index ι) (e : ι) (A : Index ι) :=
  w (A ∪ reach D e)

def paid (w : Index ι → ℝ) (v : Coeff ι) : Coeff ι :=
  fun F => v F * (w F:ℂ)

theorem Gauge.anchor_pos (g : Gauge D w p B) (e : ι) (A) : 0 < anchor w D e A :=
  g.pos _

theorem Gauge.local_budget (g : Gauge D w p B) (hi : Invariant D v) {u : ℝ}
    (hb : amount (paid w v) ≤ (Fintype.card ι:ℝ)*u) (e : ι) :
    loadAt (paid w v) D e ≤ 8*u := by
  have he (f : ι) : loadAt (paid w v) D f = loadAt (paid w v) D e := by
    obtain ⟨r,hp,rfl,hw⟩ := g.symm f e
    simp only [loadAt,near,sum_filter]
    apply Fintype.sum_equiv r.finsetCongr
    intro F
    have hd : Disjoint (r.finsetCongr F) (reach D (r f)) ↔ Disjoint F (reach D f) := by
      rw [reach,reach,← hp f]
      simp [Equiv.finsetCongr_apply]
    simp only [hd,paid,hi r hp F,hw]
    simp [Equiv.finsetCongr_apply]
  have hn := load_amount g.reg (paid w v)
  simp_rw [he] at hn
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  have : Nonempty ι := ⟨e⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  linarith

def adjusted (g : Gauge D w p B) (e : ι) := scale _ (g.anchor_pos e)

theorem Gauge.source (g : Gauge D w p B) (e : ι) (v : Coeff ι) :
    Both (adjusted g e (locals v (near D e))) (loadAt (paid w v) D e) := by
  rw [locals,map_sum]
  apply Both.sum
  intro F hf
  have he : ‖paid w v F / (F.card:ℂ)‖ = ‖v F / (F.card:ℂ)‖ * w F := by
    rw [paid,norm_div,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (g.pos F).le]
    ring
  rw [he,map_smul]
  exact (weighted_cr (g.anchor_pos e) (g.pos F).le (g.insert hf)).smul _

theorem Gauge.step (g : Gauge D w p B) (e : ι) :
    Both (adjusted g e (flip D e)) 1 :=
  weighted_fl _ _ (g.anchor_pos e) (g.equal e)

theorem Gauge.adjusted_move (g : Gauge D w p B) (e : ι) (v : Coeff ι) :
    adjusted g e (move D v e) = changeBase (adjusted g e (locals v (near D e)))
      (adjusted g e (flip D e)) := by
  rw [close_move,adjusted,scale_base]

theorem Gauge.move_diff (g : Gauge D w p B) (e : ι)
    (hc : loadAt (paid w v) D e ≤ 1/4) :
    Both (adjusted g e (move D v e - flip D e)) (4*loadAt (paid w v) D e) := by
  have ha := g.source e v
  have hw := g.step e
  rw [map_sub,g.adjusted_move]
  refine ⟨(cost_zero (ha.1.trans hc) hw.1).trans (by gcongr; exact ha.1),?_⟩
  rw [transpose_sub,base_T]
  refine (cost_zero (by rw [norm_neg]; exact ha.2.trans hc) hw.2).trans ?_
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_left ha.2 (by norm_num)

end XY.Square.Walls
