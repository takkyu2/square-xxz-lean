module

public import XXZ.ThreeRows

/-!
# Operator averages and estimates for a centered product on two windows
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

def box (S : Finset X) (A : X → Op X) : Op X :=
  (((S.card:ℝ)⁻¹:ℝ):ℂ) • ∑ i ∈ S, A i

theorem box_mul (S : Finset X) (A : X → Op X) (B : Op X) :
    box S A * B = box S (fun i => A i * B) := by rw [box,box,Matrix.smul_mul,sum_mul]

theorem mul_box (S : Finset X) (A : Op X) (B : X → Op X) :
    A * box S B = box S (fun i => A * B i) := by rw [box,box,Matrix.mul_smul,mul_sum]

theorem mean_box (ψ : Wave X) (S : Finset X) (A : X → Op X) :
    mean ψ (box S A) = avg S (fun i => mean ψ (A i)) := by
  rw [box,mean_smul,mean,ev_sum,Complex.re_sum,avg,inv_mul_eq_div]; rfl

section
omit [Fintype X]

theorem box_sub (S : Finset X) (A B : X → Op X) :
    box S (fun i => A i - B i) = box S A - box S B := by
  rw [box,box,box,sum_sub_distrib,smul_sub]

theorem box_const (hs : S.Nonempty) (A : Op X) : box S (fun _ => A) = A := by
  have he : (S.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [box,sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ he,one_smul]

theorem box_smul (S : Finset X) (A : X → Op X) (z : ℂ) :
    box S (fun i => z • A i) = z • box S A := by
  rw [box,box,← Finset.smul_sum,smul_comm]

end

def fluct (ψ : Wave X) (S : Finset X) (b : Bool) :=
  box S (fun i => dev ψ i b)
def mode (S : Finset X) := box S skew

theorem Rows.sum_three (h : Upper.Law ψ) (hr : Plain ψ) (hu : Rows ψ q T U)
    (hv : Rows ψ q T V) (hq : 0 ≤ q) (hi : i ∈ T) (b c : Bool) :
    |mean ψ (skew i * fluct ψ U b * fluct ψ V c)| ≤ 4*q^3 := by
  have he (j) (hj : j ∈ U) :
      |mean ψ (skew i * dev ψ j b * fluct ψ V c)| ≤ (4*q^2)*√(link ψ i j) := by
    have hf (k) (_ : k ∈ V) :
        |mean ψ (skew i * dev ψ j b * dev ψ k c)| ≤
        (4*√(link ψ i j))*(√(link ψ i k)*√(link ψ j k)) :=
      (skew_third h hr i j k b c).trans_eq (by ring)
    rw [fluct,mul_box,mean_box]
    apply (avg_abs_le hf).trans
    rw [avg_mul]
    exact (mul_le_mul_of_nonneg_left (hv.dual h hr hi (hu.sub hj)) (by positivity)).trans_eq
      (by ring)
  rw [fluct,mul_box,box_mul,mean_box]
  apply (avg_abs_le he).trans
  rw [avg_mul]
  exact (mul_le_mul_of_nonneg_left (hu.root h hr hq hi) (by positivity)).trans_eq (by ring)

theorem Rows.triple (h : Upper.Law ψ) (hr : Plain ψ) (hs : Rows ψ q T S)
    (hu : Rows ψ q T U) (hv : Rows ψ q T V) (hq : 0 ≤ q) (b c : Bool) :
    |mean ψ (mode S * fluct ψ U b * fluct ψ V c)| ≤ 4*q^3 := by
  rw [mode,box_mul,box_mul,mean_box]
  exact avg_abs hs.nonempty fun _ hi => hu.sum_three h hr hv hq (hs.sub hi) b c

end XY.Square.Three
