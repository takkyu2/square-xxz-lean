module

public import XXZ.Sheet.Strip.Fast

/-!
# Exchanging row and column address bits

A butterfly exchanges one row address bit with the corresponding bit in
every column address. The digit width may be the width of an entire
batch. No arithmetic is performed within a digit.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram

def pairRows (b c x y : ℕ) : ℕ :=
  let t := mask b (2*b) c
  (x &&& t) ||| ((y &&& t) <<< b)

def splitPair (b c r x y : ℕ) : ℕ :=
  pairRows b c (x >>> (r*b)) (y >>> (r*b))

def butterfly (w : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, xs => xs
  | d+1, c, xs =>
    let h := 2^d
    let high := xs.drop h
    let block := fun r => List.zipWith (splitPair (h*w) c r) xs high
    butterfly w d (2*c) (block 0) ++ butterfly w d (2*c) (block 1)

variable {b w h c i j k n d q : ℕ} {xs : List ℕ}

theorem pair_lo (hq : q < c) (hi : i < b) (x y : ℕ) :
    (pairRows b c x y).testBit (q*(2*b)+i) = x.testBit (q*(2*b)+i) := by
  have he : ((y &&& mask b (2*b) c) <<< b).testBit (q*(2*b)+i) = false := by
    rw [Nat.testBit_shiftLeft,Nat.testBit_and]
    cases q with
    | zero => simp [show ¬b ≤ i by omega]
    | succ q =>
      rw [show (q+1)*(2*b)+i-b = q*(2*b)+(b+i) by rw [Nat.succ_mul]; omega,
        mask_test (by omega : b ≤ 2*b) (by omega : q < c) (by omega : b+i < 2*b),
        decide_eq_false (by omega : ¬b+i < b), Bool.and_false,Bool.and_false]
  rw [pairRows,Nat.testBit_or,he,Bool.or_false,Nat.testBit_and,
    mask_test (by omega : b ≤ 2*b) hq (by omega : i < 2*b),
    decide_eq_true hi,Bool.and_true]

theorem pair_hi (hq : q < c) (hi : i < b) (x y : ℕ) :
    (pairRows b c x y).testBit (q*(2*b)+(b+i)) = y.testBit (q*(2*b)+i) := by
  rw [pairRows,Nat.testBit_or,Nat.testBit_and,mask_test (by omega : b ≤ 2*b) hq
    (by omega : b+i < 2*b), decide_eq_false (by omega : ¬b+i < b), Bool.and_false,
    Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega : b ≤ q*(2*b)+(b+i)),
    Bool.true_and,show q*(2*b)+(b+i)-b = q*(2*b)+i by omega,Nat.testBit_and,
    mask_test (by omega : b ≤ 2*b) hq (by omega : i < 2*b),decide_eq_true hi,Bool.and_true]

theorem split_lo (hq : q < c) (hi : i < h) (x y r w : ℕ) :
    digit w (splitPair (h*w) c r x y) (q*(2*h)+i) =
      digit w x ((2*q+r)*h+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit]
  by_cases hk : k < w
  · rw [splitPair, show (q*(2*h)+i)*w+k = q*(2*(h*w))+(i*w+k) by ring,
      pair_lo hq (lane_bound hi hk), Nat.testBit_shiftRight]
    congr 2
    ring
  · simp [hk]

theorem split_hi (hq : q < c) (hi : i < h) (x y r w : ℕ) :
    digit w (splitPair (h*w) c r x y) (q*(2*h)+(h+i)) =
      digit w y ((2*q+r)*h+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit]
  by_cases hk : k < w
  · rw [splitPair, show (q*(2*h)+(h+i))*w+k = q*(2*(h*w))+(h*w+(i*w+k)) by ring,
      pair_hi hq (lane_bound hi hk), Nat.testBit_shiftRight]
    congr 2
    ring
  · simp [hk]

theorem block_length (hl : xs.length = 2*h) (w c r : ℕ) :
    (List.zipWith (splitPair (h*w) c r) xs (xs.drop h)).length = h := by
  rw [List.length_zipWith,List.length_drop,hl]
  omega

theorem butterfly_length (hl : xs.length = 2^d) (w c : ℕ) :
    (butterfly w d c xs).length = 2^d := by
  induction d generalizing xs c with
  | zero => exact hl
  | succ d ih =>
    rw [pow_succ'] at hl
    rw [butterfly,List.length_append,ih (block_length hl _ _ _),
      ih (block_length hl _ _ _),pow_succ']
    omega

end Strip.Lanes

end SquareBand
