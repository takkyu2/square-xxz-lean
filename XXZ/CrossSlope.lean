module

public import XXZ.CrossDrive

/-!
# The transverse finite-volume difference test away from half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.PairDrive

open Finset Matrix Selection Pulse.Iso

variable {t μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t 0 μ} {a : Series t 0 μ ω}
  {ψ v : Wave (Site L)} {I O : Type} [Fintype I] [Fintype O]

open Decay

theorem amp_real (q : Box t 0 μ) :
    amplitude q.state = ((amplitude q.state).re:ℂ) := by
  have he := (Upper.fixed_ladder (0 : Site q.L) false).real q.real
  rw [q.uniform.destroy] at he
  apply Complex.ext
  · rfl
  · exact he

theorem piece (q : Box t 0 μ) (v : Wave (Site q.L)) (x : Site q.L) (b : Bool) (d : ℝ) :
    (br (tensorWave v q.v) (stir x b 0 (-d) *ᵥ tensorWave q.v q.v)).re =
      (amplitude q.state).re * d * ((br v (W x *ᵥ q.v)).re -
        (br v (W (x+project q.L (step b)) *ᵥ q.v)).re) := by
  have hx : amplitude (inBox q.L q.v) = ((amplitude q.state).re:ℂ) := amp_real q
  simp only [stir,twist,Complex.ofReal_zero,zero_smul,zero_add,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,crossover_adj,Matrix.smul_mulVec,Matrix.sub_mulVec,br_smul,br_sub,
    crossover_act,br_add,br_tensor,br_ev,q.uniform.destroy,q.uniform.create,hx,W]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem trial (hq : PureField q) (ht : 0 < t) (v : Wave (Site q.L)) (b : Bool)
    (d : Site q.L → ℝ) :
    2*t*(amplitude q.state).re * (∑ x, d x * ((br v (W x *ᵥ q.v)).re -
        (br v (W (x+project q.L (step b)) *ᵥ q.v)).re)) ≤
      (ev v q.H).re + 2*t * ∑ x, (d x)^2 := by
  obtain ⟨E,he,hg⟩ := hq
  have hu := (estimate hg ht.le q.field.le b d v).trans (price_le q.uniform q.unit ht.le b d)
  rw [he,← sub_le_iff_le_add']
  apply le_trans _ hu
  simp only [probe,Matrix.sum_mulVec,Matrix.smul_mulVec,br_sum,br_smul,Complex.re_sum,
    Complex.re_ofReal_mul,piece,Finset.mul_sum]
  exact le_of_eq (congrArg (· - (ev v (gapOp t 0 μ q.h E q.L)).re)
    (sum_congr rfl (fun _ _ => by ring)))

theorem dispersed (hq : PureField q) (ht : 0 < t) (v : Wave (Site q.L)) (b : Bool)
    (j : O ↪ Cell) (hj : Function.Injective (project q.L ∘ j)) (w : O → ℝ) :
    2*t*(amplitude q.state).re *
      (∑ y, w y * (field q v (j y) - field q v (j y + step b))) ≤
        (ev v q.H).re + 2*t * ∑ y, (w y)^2 := by
  let p : O ↪ Site q.L := ⟨_,hj⟩
  have he := trial hq ht v b (Instrument.spread p w)
  rw [Instrument.spread_square,Instrument.spread_sum p w (fun x r => r *
    ((br v (W x *ᵥ q.v)).re - (br v (W (x+project q.L (step b)) *ᵥ q.v)).re)) (by simp)] at he
  simp only [field,project_add]
  exact he

end XY.Square.PairDrive
