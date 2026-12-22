module

public import XXZ.LoomBatch
public import XXZ.Sheet.Strip.Stack

/-!
# Selecting the negative signs on both virtual indices with two word masks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {n w : ℕ}

open SquareBand.Gram

namespace Contraction
variable {I : Type} [Fintype I]

def signs : ℕ :=
  (((1 <<< 640)-1) <<< 576) * spaced 1216 9 +
    ((((1 <<< 576)-1) * spaced 1216 10) <<< 10944)

def fill : ℕ :=
  offset 64 * spaced 64 9 * spaced 1216 9 +
    ((offset 64 * spaced 64 10 * spaced 1216 10) <<< 11520)

def negative (x : ℕ) := (x &&& signs) ||| fill

set_option maxHeartbeats 5000000 in
theorem pattern :
    Test.each 19 fun i => Test.each 19 fun j =>
    let h := Board.sign i * Board.sign j == 1
    SquareBand.Gram.digit 64 signs (i*19+j) == (bif h then 0 else 2^64-1) &&
    SquareBand.Gram.digit 64 fill (i*19+j) == (bif h then offset 64 else 0) := by
  decide +kernel

theorem combine (x y z i : ℕ) :
    SquareBand.Gram.digit 64 ((x &&& y) ||| z) i =
      ((SquareBand.Gram.digit 64 x i &&& SquareBand.Gram.digit 64 y i) ||| SquareBand.Gram.digit 64 z i) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [digit_bit,Nat.testBit_or,Nat.testBit_and]
  cases decide (j < 64) <;> simp

theorem switch (x : ℕ) (i j : V) :
    entry 64 x (i.val*19+j.val) - 2 * entry 64 (negative x) (i.val*19+j.val) =
      Board.sign i * entry 64 x (i.val*19+j.val) * Board.sign j := by
  have hm := Test.each_iff.mp (Test.each_iff.mp pattern i) j
  simp only [Bool.and_eq_true,beq_iff_eq] at hm
  have he : Board.sign i * Board.sign j = 1 ∨ Board.sign i * Board.sign j = -1 := by
    unfold Board.sign; split <;> split <;> norm_num
  rw [show Board.sign i * entry 64 x (i.val*19+j.val) * Board.sign j =
    Board.sign i * Board.sign j * entry 64 x (i.val*19+j.val) by ring]
  simp only [entry,negative,combine,hm.1,hm.2]
  rcases he with h|h
  · simp [h,offset]
  simp only [h,show ((-1:ℤ) == 1) = false by decide,Bool.cond_false,
    Nat.and_two_pow_sub_one_eq_mod,Nat.or_zero,Nat.mod_eq_of_lt
      (show SquareBand.Gram.digit 64 x (i.val*19+j.val) < 2^64 from Nat.mod_lt _ (by positivity))]
  ring

end Contraction

end XY.Square.Weld.Loom
