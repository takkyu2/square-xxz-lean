module

public import XXZ.Sheet.Strip.Resize

/-!
# Transposition without one operation per matrix entry

A binary merge interleaves two blocks with a common number of columns.
Neither matrix dimension has to be a power of two.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram

theorem nested {m i : ℕ} (hi : i < m) (w x j : ℕ) :
    digit w (digit (m*w) x j) i = digit w x (j*m+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit, digit_bit, digit_bit]
  by_cases hk : k < w
  · rw [decide_eq_true (lane_bound hi hk), Bool.true_and]
    congr 2
    ring
  · simp [hk]

theorem low_digit {m i : ℕ} (hi : i < m) (w x y : ℕ) :
    digit w (x + 2^(m*w)*y) i = digit w x i := by
  have h : digit (m*w) (x+2^(m*w)*y) 0 = digit (m*w) x 0 := by
    simp [digit,Nat.add_mul_mod_self_left]
  have hh := congrArg (fun z => digit w z i) h
  rwa [nested hi, nested hi, zero_mul, zero_add] at hh

theorem high_digit {m x : ℕ} (w y i : ℕ) (hx : x < 2^(m*w)) :
    digit w (x + 2^(m*w)*y) (m+i) = digit w y i := by
  rw [digit, Nat.shiftRight_eq_div_pow, mul_add, mul_comm w m, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx,
    zero_add, digit, Nat.shiftRight_eq_div_pow]

def pivot (xs : List ℕ) : ℕ := xs.length / 2

def transpose (w n d : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => xs.headD 0
  | k+1, xs =>
    if xs.length ≤ 1 then xs.headD 0 else
    let m := pivot xs
    interlace (m*w) ((xs.length-m)*w) n d
      (transpose w n d k (xs.take m)) (transpose w n d k (xs.drop m))

theorem transpose_digit {w n d k i j : ℕ} {xs : List ℕ}
    (hw : 0 < w) (hd : n ≤ 2^d) (hk : xs.length ≤ 2^k)
    (hi : i < xs.length) (hj : j < n) :
    digit w (transpose w n d k xs) (j*xs.length+i) = digit w xs[i] j := by
  induction k generalizing xs i with
  | zero =>
    have h : xs.length = 1 := by rw [pow_zero] at hk; omega
    have hh : i = 0 := by omega
    subst i
    cases xs with
    | nil => simp at h
    | cons a l => simp [transpose, h]
  | succ k ih =>
    rw [transpose]
    split
    · have h : xs.length = 1 := by omega
      have hh : i = 0 := by omega
      subst i
      cases xs with
      | nil => simp at h
      | cons a l => simp [h]
    · let m := pivot xs
      have hm : m = xs.length / 2 := rfl
      have hml : 0 < m := by omega
      have hmr : m < xs.length := by omega
      have hsplit : xs.length*w = m*w+(xs.length-m)*w := by
        rw [← add_mul, Nat.add_sub_of_le hmr.le]
      have hl : (xs.take m).length = m := by rw [List.length_take, min_eq_left hmr.le]
      have hr : (xs.drop m).length = xs.length-m := List.length_drop
      rw [pow_succ] at hk
      dsimp only
      rw [← nested hi, hsplit, interlace_digit (by positivity) hd hj]
      by_cases hb : i < m
      · rw [low_digit hb, nested hb]
        have ht := ih (xs := xs.take m) (i := i) (by omega) (by omega)
        simp only [List.getElem_take, hl] at ht
        exact ht
      · have hz : i-m < (xs.drop m).length := by omega
        have ht := ih (xs := xs.drop m) (i := i-m) (by omega) hz
        rw [hr, List.getElem_drop] at ht
        have hei : m+(i-m) = i := by omega
        simp only [hei] at ht
        conv_lhs => arg 3; rw [← hei]
        have hx : digit (m*w) (transpose w n d k (xs.take m)) j < 2^(m*w) :=
          Nat.mod_lt _ (by positivity)
        rw [high_digit w _ _ hx, nested (show i-m < xs.length-m by omega)]
        exact ht

end Strip.Lanes

end SquareBand
