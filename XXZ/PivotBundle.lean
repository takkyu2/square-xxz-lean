module

public import XXZ.PivotCharge

/-!
# Coherent trial assembled across adjacent particle numbers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

def bundle (ψ : Wave (Site L)) (k d : ℕ) := ∑ i ∈ range (d+1), run ψ k i

def gain (ψ : Wave (Site L)) (k i : ℕ) :=
  2*(br (run ψ k (i+1)) (ladder 0 false *ᵥ run ψ k i)).re

theorem gain_sum (hc : HasCount N ψ) (k d : ℕ) :
    2*(ev (bundle ψ k d) (ladder 0 false)).re = ∑ i ∈ range d, gain ψ k i := by
  rw [← br_ev,bundle,mulVec_sum,br_sum,sum_range_succ,sum_br,
    sum_eq_zero (fun i hi => unmatched hc k (mem_range.mp hi).ne),add_zero,
    Complex.re_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_br,sum_eq_single_of_mem (i+1) (mem_range.mpr (by have := mem_range.mp hi; omega))
    (fun j _ h => unmatched hc k h)]
  rfl

theorem mass_sum (hc : HasCount N ψ) (k d : ℕ) :
    mass (bundle ψ k d) = ∑ i ∈ range (d+1), mass (run ψ k i) := by
  apply Complex.ofReal_injective
  rw [← br_self,bundle,br_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_br,sum_eq_single_of_mem i hi (fun j _ h => disjoint hc k h),br_self]

theorem direction_le (k L : ℕ) : ‖direction L k‖ ≤ 1 :=
  unit_le (wide_norm ..) _

theorem degree (k L d : ℕ) : ‖direction L k ^ d‖ ≤ 1 :=
  (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (direction_le ..))

theorem mass_range (hc : HasCount N ψ) (hv : mass ψ = 1) (k d : ℕ) :
    1 ≤ mass (bundle ψ k d) ∧ mass (bundle ψ k d) ≤ d+1 := by
  rw [mass_sum hc]
  constructor
  · have h := single_le_sum (f:=fun i => mass (run ψ k i)) (fun _ _ => mass_nonneg _)
      (show 0 ∈ range (d+1) from mem_range.mpr (Nat.zero_lt_succ _))
    simpa only [run,pow_zero,one_mulVec,hv] using h
  calc _ ≤ ∑ _i ∈ range (d+1), (1:ℝ) :=
          sum_le_sum fun i _ => (Cloud.matrix_le hv.le (degree k L i)).trans_eq (one_pow _)
       _ = _ := by simp

end XY.Square.Pivot
