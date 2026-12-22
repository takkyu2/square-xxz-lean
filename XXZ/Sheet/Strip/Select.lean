module

public import XXZ.Sheet.Strip.Vertical

/-!
# Exact absolute row sums in parallel lanes

One bit identifies a nonnegative coordinate. Replicating each such bit
throughout its lane selects the corresponding unsigned digits. A single
reduction modulo the radix minus one sums the absolute values. A separate
bound ensures that the residue determines the whole sum.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def signs (a b n x : ℕ) := (x >>> (a-1)) &&& mask 1 b n

def marked (a b n x : ℕ) := x &&& (signs a b n x * ((1 <<< b)-1))

def absForm (a b n x : ℕ) : ℤ :=
  2 * ((marked a b n x : ℤ) - (offset a : ℤ) * signs a b n x) -
    linear b n (offset a) x

def height (a b n x : ℕ) : ℤ :=
  absForm a b n (normal b n x) % ((2:ℤ)^b - 1)

variable {a b n i x : ℕ}

theorem raw_encode (hb : 0 < b) (hx : x < 2^(b*n)) :
    (x : ℤ) = form b n (fun i => (digit b x i : ℤ)) := by
  simpa [linear, form, scalar] using encode hb hx 0

theorem signs_bit (ha : 0 < a) (hab : a ≤ b) (hi : i < n) (x : ℕ) (j : ℕ) :
    (digit b (signs a b n x) i).testBit j =
      (decide (j = 0) && (digit b x i).testBit (a-1)) := by
  rw [digit_bit, digit_bit, signs, Nat.testBit_and, Nat.testBit_shiftRight,
    decide_eq_true (by omega : a-1 < b)]
  by_cases hj : j < b
  · rw [mask_test (by omega : 1 ≤ b) hi hj]
    by_cases hj' : j = 0
    · simp [hj',show 0 < b by omega,add_comm]
    · simp [hj',show ¬ j < 1 by omega]
  · simp [hj,show j ≠ 0 by omega]

theorem signs_digit (ha : 0 < a) (hab : a ≤ b) (hi : i < n)
    (hx : digit b x i < 2^a) :
    digit b (signs a b n x) i = if offset a ≤ digit b x i then 1 else 0 := by
  have hx' : digit b x i / 2^(a-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', Nat.sub_add_cancel ha]
    exact hx
  have ht : (digit b x i).testBit (a-1) = decide (offset a ≤ digit b x i) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hx']
    have hl : digit b x i / 2^(a-1) < 1 ↔ digit b x i < 1 * 2^(a-1) :=
      Nat.div_lt_iff_lt_mul (by positivity)
    rw [one_mul] at hl
    unfold offset
    simp only [decide_eq_decide]
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [signs_bit ha hab hi, ht]
  split
  · rename_i h
    simp [h]
    simpa [Nat.lt_one_iff] using (Nat.testBit_two_pow_sub_one 1 j).symm
  · rename_i h
    simp [h]

theorem marked_digit (ha : 0 < a) (hab : a ≤ b) (hi : i < n) (hx : x < 2^(b*n))
    (hd : ∀ t < n, digit b x t < 2^a) :
    digit b (marked a b n x) i =
      if offset a ≤ digit b x i then digit b x i else 0 := by
  have hb : 0 < b := by omega
  have hz : signs a b n x < 2^(b*n) := by
    apply Nat.and_le_left.trans_lt
    exact (Nat.shiftRight_le _ _).trans_lt hx
  let f := fun t => (digit b (signs a b n x) t : ℤ) * (2^b-1)
  have he : form b n f = (↑(signs a b n x * ((1 <<< b)-1)) : ℤ) := by
    rw [Nat.cast_mul, Nat.shiftLeft_eq, one_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, raw_encode hb hz, form, form, Finset.sum_mul]
    exact sum_congr rfl fun t _ => by unfold f; ring
  have hf (t : ℕ) (ht : t < n) : 0 ≤ f t ∧ f t < 2^b := by
    unfold f
    have hu : 0 < (2:ℤ)^b := by positivity
    rw [signs_digit ha hab ht (hd t ht)]
    split <;> simp
    omega
  have hr := read hf hi
  rw [he, Int.toNat_natCast] at hr
  unfold f at hr
  rw [signs_digit ha hab hi (hd i hi)] at hr
  have hand (y z : ℕ) :
      digit b (y &&& z) i = digit b y i &&& digit b z i := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [digit_bit, Nat.testBit_and]
    cases decide (j < b) <;> simp
  rw [marked, hand]
  split
  · rename_i h
    rw [ite_eq_left h,Nat.cast_one,one_mul] at hr
    have ht : digit b (signs a b n x * ((1 <<< b)-1)) i = 2^b-1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^b from Nat.one_le_pow _ _ (by decide))]
      simpa using hr
    rw [ht, Nat.and_two_pow_sub_one_eq_mod, digit, Nat.mod_mod]
  · rename_i h
    rw [ite_eq_right h,Nat.cast_zero,zero_mul] at hr
    rw [show digit b (signs a b n x * ((1 <<< b)-1)) i = 0 by exact_mod_cast hr]
    simp

end Strip.Lanes

end SquareBand
