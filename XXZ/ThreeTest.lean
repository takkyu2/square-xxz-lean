module

public import XXZ.ThreeCurrent

/-!
# Testing the difference of two windows with the two transverse averages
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

def Test (ψ w : Wave X) (r : ℝ) (U V : Finset X) :=
  ∀ i ∈ U, ∀ j ∈ V, |(br w (flow i j *ᵥ ψ)).re| ≤ r

theorem br_box (ψ w : Wave X) (U : Finset X) (A : X → Op X) :
    (br w (box U A *ᵥ ψ)).re = avg U (fun i => (br w (A i *ᵥ ψ)).re) := by
  rw [box,Matrix.smul_mulVec,Matrix.sum_mulVec,br_smul,br_sum,Complex.re_ofReal_mul,
    Complex.re_sum,avg,inv_mul_eq_div]

theorem Test.pair {w : Wave X} (he : Test ψ w r U V) (hu : U.Nonempty)
    (hv : V.Nonempty) : |(br w (long U V *ᵥ ψ)).re| ≤ r := by
  rw [long,br_box]
  apply avg_abs hu
  intro i hi
  rw [br_box]
  exact avg_abs hv (he i hi)

theorem mode_inner (ψ : Wave X) (S : Finset X) (A : Op X) :
    (br (mode S *ᵥ ψ) (A *ᵥ ψ)).re = -mean ψ (mode S * A) := by
  rw [br_adj,mulVec_mulVec,br_ev,mode_adj,neg_mul,← neg_one_smul ℂ (mode S*A),
    ev_smul,neg_one_mul,Complex.neg_re,mean]

theorem Rows.bound (h : Upper.Law ψ) (hr : Plain ψ) (ha : Aligned ψ s)
    (hs : Rows ψ q T S) (hu : Rows ψ q T U) (hv : Rows ψ q T V)
    (hq : 0 ≤ q) (he : Test ψ (mode S *ᵥ ψ) r U V) :
    |s*(br (mode S *ᵥ ψ) (mode V *ᵥ ψ - mode U *ᵥ ψ)).re| ≤ r+8*q^3 := by
  have hz := he.pair hu.nonempty hv.nonempty
  rw [mode_inner,ha.windows hu.nonempty hv.nonempty,mul_sub,Matrix.mul_smul,
    mul_sub,mul_sub,mean_sub,mean_smul,mean_sub,mean_sub,← mul_assoc,← mul_assoc] at hz
  have h₁ := hs.triple h hr hu hv hq true false
  have h₂ := hs.triple h hr hv hu hq true false
  rw [br_sub,Complex.sub_re,mode_inner,mode_inner]
  rw [abs_le] at hz h₁ h₂ ⊢
  constructor <;> linarith only [hz,h₁,h₂]

theorem difference (h : Upper.Law ψ) (hr : Plain ψ) (ha : Aligned ψ s)
    (hu : Rows ψ q T U) (hv : Rows ψ q T V) (hq : 0 ≤ q)
    (he : Test ψ (mode U *ᵥ ψ) r U V) (hf : Test ψ (mode V *ᵥ ψ) r U V) :
    s*mass (mode V *ᵥ ψ - mode U *ᵥ ψ) ≤ 2*r+16*q^3 := by
  have h₁ := abs_le.mp (hu.bound h hr ha hu hv hq he)
  have h₂ := abs_le.mp (hv.bound h hr ha hu hv hq hf)
  rw [← Complex.ofReal_re (mass _),← br_self,sub_br,Complex.sub_re]
  linarith only [h₁,h₂]

end XY.Square.Three
