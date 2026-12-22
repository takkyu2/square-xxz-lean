module

public import XXZ.Sheet.Strip.Move
public import XXZ.Sheet.Strip.Product

/-! Parallel changes of lane width, including truncation at an arbitrary bit. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def enlarge (a b n d x : ℕ) : ℕ :=
  (spread a b d 1 x &&& mask a b n) % (1 <<< (b*n))

def trim (a b n d s x : ℕ) : ℕ :=
  collectLanes a b d 1 (x >>> s) % (1 <<< (a*n))

theorem enlarge_bound (a b n d x : ℕ) :
    enlarge a b n d x < 2^(b*n) := by
  rw [enlarge, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_lt _ (by positivity)

theorem trim_bound (a b n d s x : ℕ) :
    trim a b n d s x < 2^(a*n) := by
  rw [trim, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_lt _ (by positivity)

theorem enlarge_digit {a b n d i : ℕ} (hab : a ≤ b) (hd : n ≤ 2^d)
    (hi : i < n) (x : ℕ) : digit b (enlarge a b n d x) i = digit a x i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, digit_bit]
  by_cases hj : j < b
  · have h : i*b+j < b*n := by rw [mul_comm b n]; exact lane_bound hi hj
    rw [enlarge, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true h,
      Bool.true_and, decide_eq_true hj, Bool.true_and, Nat.testBit_and, mask_test hab hi hj]
    by_cases hj' : j < a
    · have hs := spread_test hab (by decide : 0 < 1) (hi.trans_le hd) hj' x
      simp only [zero_mul, zero_add] at hs
      rw [hs, Bool.and_comm]
    · simp [hj']
  · simp [hj, show ¬ j < a by omega]

theorem trim_digit {a b n d s i : ℕ} (hab : s+a ≤ b) (hd : n ≤ 2^d)
    (hi : i < n) (x : ℕ) :
    digit a (trim a b n d s x) i = (digit b x i >>> s) % 2^a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, digit_bit]
  by_cases hj : j < a
  · have h : i*a+j < a*n := by rw [mul_comm a n]; exact lane_bound hi hj
    have ht := collect_test (by omega : a ≤ b) (by decide : 0 < 1) (hi.trans_le hd) hj
      (x >>> s)
    simp only [zero_mul, zero_add] at ht
    rw [trim, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true h,
      Bool.true_and, ht, Nat.testBit_shiftRight, decide_eq_true (by omega : s+j < b),
      Bool.true_and]
    congr 2
    ring
  · simp [hj]

theorem trim_zero {a b n d i : ℕ} (hab : a ≤ b) (hd : n ≤ 2^d)
    (hi : i < n) (x : ℕ) :
    digit a (trim a b n d 0 x) i = digit b x i % 2^a := by
  simpa using trim_digit (s := 0) (a := a) (b := b) (by omega) hd hi x

def interlace (a b n d x y : ℕ) : ℕ :=
  enlarge a (a+b) n d x + (enlarge b (a+b) n d y <<< a)

theorem interlace_form {a b n d : ℕ} (hw : 0 < a+b) (hd : n ≤ 2^d) (x y : ℕ) :
    (interlace a b n d x y : ℤ) = form (a+b) n
      (fun i => (digit a x i : ℤ) + 2^a * (digit b y i : ℤ)) := by
  have hu (k : ℕ) (hk : k ≤ a+b) (z : ℕ) :
      (enlarge k (a+b) n d z : ℤ) = form (a+b) n (fun i => (digit k z i : ℤ)) := by
    have h := encode hw (enlarge_bound k (a+b) n d z) 0
    simp only [linear, Nat.cast_zero, zero_mul, sub_zero] at h
    rw [h, form, form]
    refine sum_congr rfl fun i hi => ?_
    rw [scalar, enlarge_digit hk hd (mem_range.mp hi), Nat.cast_zero, sub_zero]
  rw [interlace, Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    hu a (by omega), hu b (by omega), mul_comm _ ((2:ℤ)^a), form_add,
    form_scale (a+b) n ((2:ℤ)^a) (fun i => (digit b y i : ℤ))]

theorem interlace_digit {a b n d i : ℕ} (hw : 0 < a+b) (hd : n ≤ 2^d)
    (hi : i < n) (x y : ℕ) : digit (a+b) (interlace a b n d x y) i =
      digit a x i + 2^a * digit b y i := by
  let f (j : ℕ) : ℤ := (digit a x j : ℤ) + 2^a * (digit b y j : ℤ)
  have h (j : ℕ) (_ : j < n) : 0 ≤ f j ∧ f j < 2^(a+b) := by
    unfold f
    constructor
    · positivity
    · have hu : digit a x j < 2^a := Nat.mod_lt _ (by positivity)
      have hv : digit b y j < 2^b := Nat.mod_lt _ (by positivity)
      have hl := Nat.mul_le_mul_left (2^a) hv
      rw [Nat.mul_succ] at hl
      rw [pow_add]
      exact_mod_cast (show digit a x j + 2^a * digit b y j < 2^a * 2^b by omega)
  have hr := read h hi
  rw [show form (a+b) n f = _ from (interlace_form hw hd x y).symm, Int.toNat_natCast] at hr
  unfold f at hr
  exact_mod_cast hr

end Strip.Lanes

end SquareBand
