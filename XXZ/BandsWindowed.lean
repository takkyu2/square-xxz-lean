module

public import XXZ.BandsProduct

/-!
# A convolution with seven interleaved output columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def moveBy (d n : ℕ) (U : Data) : Data :=
  fun i => if d ≤ i ∧ i < d+n then U (i-d) else 0

theorem moved {d l : ℕ} (h : d+n ≤ l) (w : ℕ) (U : Data) :
    Strip.Lanes.form w l (moveBy d n U) = 2^(w*d) * Strip.Lanes.form w n U := by
  unfold Strip.Lanes.form
  rw [← Nat.add_sub_of_le h, sum_range_add,sum_range_add]
  have h₁ : ∑ i ∈ range d, moveBy d n U i * 2^(w*i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [moveBy,ite_eq_right (by have := mem_range.mp hi; omega),zero_mul]
  have h₂ : ∑ i ∈ range (l-(d+n)), moveBy d n U (d+n+i) * 2^(w*(d+n+i)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [moveBy,ite_eq_right (by omega),zero_mul]
  rw [h₁,h₂,zero_add,add_zero,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [moveBy,ite_eq_left (by have := mem_range.mp hi; omega),Nat.add_sub_cancel_left,
    Nat.mul_add,pow_add]
  ring

def output (U Y : Data) : Data :=
  fun i => ∑ j ∈ range 26, Y j * moveBy (25-j) 182 U i

def reverseWord (Y : Data) :=
  ∑ j ∈ range 26, Y j * 2^(352*(25-j))

theorem output_eq (U Y : Data) :
    Strip.Lanes.form 352 207 (output U Y) =
      reverseWord Y * Strip.Lanes.form 352 182 U := by
  unfold output
  rw [form_sum 352 207 (range 26) (fun j i => Y j * moveBy (25-j) 182 U i),
    reverseWord,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [form_scale,moved (by omega),mul_assoc]

def interleave (C : Chart) (X : Data) : Data :=
  fun i => columnVal C X (i/26) (i%26)

theorem center_val (C : Chart) (X Y : Data) (hk : k < 7) :
    output (interleave C X) Y (26*k+25) = product C X Y k := by
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [moveBy,ite_eq_left (by omega),interleave,show (26*k+25-(25-j))/26=k by omega,
    show (26*k+25-(25-j))%26=j by omega,mul_comm]

end XY.Square.Bands.Ledger
