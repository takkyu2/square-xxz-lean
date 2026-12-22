module

public import XXZ.Sheet.Strip.Turn

/-!
# Checked reduction of fixed-point precision

The output of a right shift is biased anew for the shorter lanes.
The equality tested here retains every high bit of the input. An
out-of-range value cannot pass by truncation.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def margin (b w s : ℕ) : ℕ := offset (b-s) - offset w

def floorTest (b w n d s x y : ℕ) : Bool :=
  (x >>> s) &&& mask (b-s) b n ==
    enlarge w b n d y + margin b w s * spaced b n

def floorWord (b w n d s x : ℕ) : ℕ :=
  trim w b n d s (normal b n x - ((margin b w s * spaced b n) <<< s))

variable {b w n d s i x y : ℕ}

theorem shift_digit (hs : s ≤ b) (hi : i < n) (x : ℕ) :
    digit b ((x >>> s) &&& mask (b-s) b n) i = digit b x i >>> s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,Nat.testBit_shiftRight,digit_bit]
  by_cases hj : j < b
  · rw [Nat.testBit_and,mask_test (by omega : b-s ≤ b) hi hj,Nat.testBit_shiftRight]
    by_cases hk : j < b-s
    · simp [hj,hk,show s+j < b by omega]
      congr 1
      ring
    · simp [hk,show ¬ s+j < b by omega]
  · simp [hj,show ¬ s+j < b by omega]

theorem offset_mono (h : w ≤ b) : offset w ≤ offset b := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right h 1)

theorem rebias_digit (hw : 0 < w) (hs : s+w ≤ b) (hd : n ≤ 2^d) (hi : i < n) (y : ℕ) :
    digit b (enlarge w b n d y + margin b w s * spaced b n) i =
      digit w y i + margin b w s := by
  have hb : 0 < b := by omega
  have he := encode hb (enlarge_bound w b n d y) 0
  simp only [linear,Nat.cast_zero,zero_mul,sub_zero] at he
  let f := fun j => scalar b 0 (enlarge w b n d y) j + (margin b w s:ℤ)
  have hh (j : ℕ) (hj : j < n) : 0 ≤ f j ∧ f j < 2^b := by
    unfold f
    rw [scalar,enlarge_digit (by omega) hd hj,Nat.cast_zero,sub_zero]
    have h₀ : digit w y j < 2^w := Nat.mod_lt _ (by positivity)
    have h₁ : 2^w = 2*offset w := by rw [offset,← pow_succ', Nat.sub_add_cancel hw]
    have h₂ : 2^b = 2*offset b := by rw [offset,← pow_succ', Nat.sub_add_cancel hb]
    have h₃ := offset_mono (show w ≤ b - s by omega)
    have h₄ := offset_mono (show b - s ≤ b by omega)
    constructor
    · positivity
    · exact_mod_cast (show digit w y j + margin b w s < 2^b by unfold margin; omega)
  have hr := read hh hi
  have hf : form b n f = (↑(enlarge w b n d y + margin b w s * spaced b n):ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, he]
    unfold f
    rw [form_add,form_const hb]
  rw [hf,Int.toNat_natCast] at hr
  unfold f at hr
  rw [scalar,enlarge_digit (by omega) hd hi,Nat.cast_zero,sub_zero] at hr
  exact_mod_cast hr

theorem floorTest.entry (hw : 0 < w) (hs : s+w ≤ b) (hd : n ≤ 2^d)
    (h : floorTest b w n d s x y = true) (hi : i < n) :
    scalar w (offset w) y i = scalar b (offset b) x i / 2^s := by
  rw [floorTest,beq_iff_eq] at h
  have hh := congrArg (fun u => digit b u i) h
  rw [shift_digit (by omega) hi, rebias_digit hw hs hd hi,Nat.shiftRight_eq_div_pow] at hh
  have ho : offset b = offset (b-s)*2^s := by
    rw [offset,offset,← pow_add,show b-s-1+s = b-1 by omega]
  have ht := offset_mono (show w ≤ b-s by omega)
  have hx : (↑(digit b x i):ℤ) / 2^s = (↑(digit w y i + margin b w s):ℤ) := by
    exact_mod_cast hh
  rw [scalar,scalar,ho,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Int.sub_mul_ediv_right _ _ (by positivity),hx,margin,Nat.cast_add,Nat.cast_sub ht]
  ring

end Strip.Lanes

end SquareBand
