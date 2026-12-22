module

public import XXZ.BandsCache

/-!
# Two packed matrix products for the integrated odd moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def tokens (z t : ℕ) : Tokens := fun p => Factor.packet z (25*t+pinIndex p)
def token (z t a b : ℕ) := raw 2504 z (25*t+(a*5+b))

theorem token_at (z t : ℕ) (a b : Tap) : token z t a.val b.val = tokens z t (a,b) := by
  rw [token,raw_eq]
  rfl

def four (z : ℕ) : ℤ := (enlarge 88 480 4 2 z:ℤ) -
  (2:ℤ)^87*((spaced 480 4:ℤ)-1)

theorem four_pack (z : ℕ) : four z = rowPack 480 4 (data z) := by
  rw [four,row_pack]
  have he := encode (by decide : 0 < 480) (enlarge_bound 88 480 4 2 z) (2^87)
  unfold linear at he
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  rw [sub_eq_add_neg,mul_sub,neg_sub,← add_sub_assoc,add_comm,add_sub_assoc,he]
  unfold Strip.Lanes.form
  rw [sum_range_succ' _ 3,sum_range_succ' (fun j => data z j * 2^(480*j)) 3]
  have h (i : ℕ) (hi : i < 4) :
      scalar 480 (2^87) (enlarge 88 480 4 2 z) i = (digit 88 z i : ℤ) - 2^87 := by
    rw [scalar,enlarge_digit (by decide) (by decide) hi,Nat.cast_pow,Nat.cast_ofNat]
  rw [h 0 (by decide),add_comm (2^87*1 : ℤ),add_assoc]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j hj => ?_
    rw [h _ (by have := mem_range.mp hj; omega)]
    simp [data,scalar]
  · simp [data,scalar]

def contribute (x y z t : ℕ) : ℤ :=
  isum 5 fun j => (isum 5 fun i => four (token z t i j) * quadrature 1920 x i) *
    quadrature 11520 y j

def totalInv (z t : ℕ) : ℤ :=
  countNat 5 fun i => countNat 5 fun j => raw 88 (token z t i j) 0

theorem pin_sum (f : Pin → ℤ) :
    (∑ p, f p) = ∑ i : Tap, ∑ j : Tap, f (i,j) := Fintype.sum_prod_type _

theorem contrib_eq {x y : ℕ} (h : Cached n I x) (g : Cached n J y) (z t : ℕ) :
    contribute x y z t = foldPrice (totalsAt n I J (tokens z t)) := by
  rw [fold_totals,pin_sum,sum_comm]
  simp only [contribute,isum_eq,← Fin.sum_univ_eq_sum_range,sum_mul,token_at,four_pack,
    h.quad,g.quad]

theorem total_inv_eq (z t : ℕ) : totalInv z t = sumsAt (tokens z t) 0 := by
  rw [sumsAt,pin_sum]
  simp only [totalInv,countNat_eq,← Fin.sum_univ_eq_sum_range,token_at,raw_eq,Nat.cast_sum,
    data,scalar,↓reduceIte,Nat.cast_zero,sub_zero]

end XY.Square.Bands.Ledger
