module

public import XXZ.BandsWindowed

/-!
# Guard bounds for the integer matrix product
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def Limited (C : Chart) :=
  ∀ k < 7, ∀ i < 26, ∀ j < 26, |C k i j + C k j i| ≤ 2^88

def Small (X : Data) := ∀ i < 26, |X i| ≤ 2^123

theorem small_ctrl (hi : Within n I) (p : Tap) : Small (ctrlInt n I p) := by
  intro i h
  have hh := hi.control p (k:=(i:ℤ)) (by simpa using Nat.le_of_lt_succ h)
  have hh' := control_bound (2^n) I p i
  have hb : |ctrlReal n I p i| ≤ 17 := by
    have ht := abs_le.mp hh
    have hp := abs_le.mp hh'
    rw [abs_le]
    constructor <;> linarith
  rw [ctrlReal,Int.natAbs_natCast,abs_div,abs_of_pos ctrl_pos,div_le_iff₀ ctrl_pos] at hb
  exact_mod_cast (hb.trans (show (17:ℝ)*ctrlDen ≤ 2^123 by norm_num [ctrlDen,precision]))

theorem inter_bound {C : Chart} (hc : Limited C) {X : Data} (hx : Small X)
    (hi : i < 182) : |interleave C X i| ≤ 2^216 := by
  unfold interleave columnVal
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ ∈ range 26, ((2:ℤ)^88*2^123))
  · refine sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul (hc _ (by omega) _ (mem_range.mp hj) _ (by omega))
      (hx _ (mem_range.mp hj)) (abs_nonneg _) (by positivity)
  · norm_num

set_option exponentiation.threshold 512 in
theorem output_bound {C : Chart} (hc : Limited C) {X Y : Data} (hx : Small X) (hy : Small Y)
    (i : ℕ) : |output (interleave C X) Y i| ≤ 2^344 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ ∈ range 26, ((2:ℤ)^123*2^216))
  · refine sum_le_sum fun j hj => ?_
    rw [abs_mul,moveBy]
    apply mul_le_mul (hy _ (mem_range.mp hj)) _ (abs_nonneg _) (by positivity)
    split
    · exact inter_bound hc hx (by omega)
    · norm_num
  · norm_num

end XY.Square.Bands.Ledger
