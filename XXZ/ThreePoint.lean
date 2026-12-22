module

public import XXZ.ThreeTest
public import XXZ.TimeVar

/-!
# The perpendicular variance controls each ladder variance on the same window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}
  {T S U V : Finset X} {D : ℝ}

omit [Fintype X] in
theorem avg_mono {f g : X → ℝ} (h : ∀ i ∈ S, f i ≤ g i) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem Aligned.adj (ha : Aligned ψ s) (i : X) (a : Bool) :
    (dev ψ i a)ᴴ = -dev ψ i (!a) := by
  cases a <;> simp [ha.up,ha.down,conjTranspose_smul,ladder_adj]

theorem fluct_var (h : Upper.Law ψ) (hr : Plain ψ) (ha : Aligned ψ s)
    (S : Finset X) (b : Bool) :
    mass (fluct ψ S b *ᵥ ψ) ≤ mass (mode S *ᵥ ψ) := by
  have hv : (fluct ψ S b)ᴴ = box S (fun i => (dev ψ i b)ᴴ) := by
    simp [fluct,box,conjTranspose_smul,conjTranspose_sum]
  rw [← Complex.ofReal_re (mass (fluct ψ S b *ᵥ ψ)),← ev_square,hv,box_mul,mode_mass hr]
  change mean ψ _ ≤ _
  simp only [fluct,mean_box,mul_box]
  refine avg_mono fun i _ => avg_mono fun j _ => ?_
  rw [ha.adj,neg_mul,← neg_one_smul ℂ (_*_)]
  rw [mean,ev_smul,neg_one_mul,Complex.neg_re]
  exact (neg_le_abs _).trans (second h hr i j (!b) b)

theorem Aligned.point (ha : Aligned ψ s) (hv : V.Nonempty) (hi : i ∉ V) :
    box V (fun j => flow i j) =
      ladder i true * fluct ψ V false + ladder i false * fluct ψ V true -
      (s:ℂ) • skew i := by
  unfold fluct
  rw [mul_box,mul_box,← show box V (fun _ => (s:ℂ) • skew i) = (s:ℂ) • skew i from box_const hv _]
  unfold box
  rw [← smul_add,← smul_sub,← sum_add_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : j ≠ i := by rintro rfl; contradiction
  simp only [flow,hop,ladder_commute he,ha.down,ha.up,skew_eq]
  simp only [mul_sub,Matrix.mul_smul,mul_one,smul_sub]
  abel

theorem one_point (h : Upper.Law ψ) (hr : Plain ψ) (ha : Aligned ψ s)
    (hv : V.Nonempty) (hi : i ∉ V) {w : Wave X}
    (he : ∀ j ∈ V, |(br w (flow i j *ᵥ ψ)).re| ≤ r) :
    s*(br w (skew i *ᵥ ψ)).re ≤ r + 2*√(mass w)*√(mass (mode V *ᵥ ψ)) := by
  have hb := avg_abs hv he
  rw [← br_box,ha.point hv hi,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    br_sub,br_smul,br_add,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re] at hb
  have hh (b c : Bool) : (br w ((ladder i b * fluct ψ V c) *ᵥ ψ)).re ≤
      √(mass w) * √(mass (mode V *ᵥ ψ)) := by
    rw [← mulVec_mulVec]
    exact (Complex.re_le_norm _).trans ((Time.bound ..).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        ((ladder_contracts ..).trans (fluct_var h hr ha V c))) (by positivity)))
  linarith only [(abs_le.mp hb).1,hh true false,hh false true]

end XY.Square.Three
