module

public import Mathlib
public import XXZ.Count

/-!
# Coverage and sparse summation for the hard-square inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset

theorem clear_bit (x y i : ℕ) :
    (clear x y).testBit i = (x.testBit i && !y.testBit i) := by
  change ((x ^^^ (x &&& y))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem allowed_of {x n : ℕ} (h : (520093662:ℕ).testBit n)
    (he : (east x).testBit n = false) (ha : (above x).testBit n = false) :
    allowed x n = true := by
  rw [allowed,Nat.beq_eq]
  change (1 <<< n : ℕ) &&& clear _ (east x ||| above x) = 1 <<< n
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : n = i
  · subst i; simp [clear_bit,h,he,ha]
  · simp [hi]

def cut (x n : ℕ) := 2^n * (x >>> n)

theorem cut_bit (x n i : ℕ) : (cut x n).testBit i = (decide (n ≤ i) && x.testBit i) := by
  rw [cut,Nat.testBit_two_pow_mul,Nat.testBit_shiftRight]
  by_cases hn : n ≤ i
  · rw [Nat.add_sub_of_le hn]
  · simp [hn]

theorem cut_step (x n : ℕ) (h : x.testBit n) :
    cut x n = Nat.add (cut x (n+1)) (Nat.shiftLeft 1 n) := by
  change cut x n = cut x (n+1) + (1 <<< n)
  rw [Nat.shiftLeft_eq,one_mul]
  have hlt : (2:ℕ)^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  rw [show cut x (n+1) + 2^n = cut x (n+1) ||| 2^n from Nat.two_pow_add_eq_or_of_lt hlt _]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,cut_bit,cut_bit,Nat.testBit_two_pow]
  rcases lt_trichotomy n i with hi|rfl|hi
  · simp [hi.le,hi.ne,show n+1 ≤ i from hi]
  · simp [h]
  · simp [hi.ne',hi.not_ge,show ¬n+1 ≤ i by omega]

def legal (x : ℕ) : Prop :=
  ∀ i : ℕ, x.testBit i → (520093662 : ℕ).testBit i ∧
    (east x).testBit i = false ∧ (above x).testBit i = false

theorem tree_sound (x : ℕ) (hl : legal x) (n : ℕ) (ht : tree n (cut x n) = true) :
    check x = true := by
  induction n with
  | zero => simpa [cut,tree] using ht
  | succ n ih =>
    rw [tree,Bool.and_eq_true] at ht
    apply ih
    cases hx : x.testBit n with
    | false =>
      have hu : cut x n = cut x (n+1) := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases h : n = i
        · subst i; simp [cut_bit,hx]
        · simp only [cut_bit,show n ≤ i ↔ n+1 ≤ i by omega]
      rw [hu]
      exact ht.1
    | true =>
      rw [cut_step x n hx]
      obtain ⟨hp,he,ha⟩ := hl n hx
      have hy : allowed (cut x (n+1)) n := by
        apply allowed_of hp
        · change ((cut x (n+1) >>> 1) &&& 243136462).testBit n = false
          change ((x >>> 1) &&& 243136462).testBit n = false at he
          simp only [Nat.testBit_and,Nat.testBit_shiftRight,cut_bit] at he ⊢
          simpa [show n+1 ≤ 1+n by omega] using he
        · change ((cut x (n+1) >>> 6) &&& 8126430).testBit n = false
          change ((x >>> 6) &&& 8126430).testBit n = false at ha
          simp only [Nat.testBit_and,Nat.testBit_shiftRight,cut_bit] at ha ⊢
          simpa [show n+1 ≤ 6+n by omega] using ha
      simpa only [hy,Bool.cond_true] using ht.2

theorem legal_lt (x : ℕ) (h : legal x) : x < 2^30 :=
  (Nat.le_of_testBit fun i hi => (h i hi).1).trans_lt (by decide)

theorem legal_check (hc : tree 30 0 = true) (x : ℕ) (hl : legal x) : check x = true := by
  apply tree_sound x hl 30
  rwa [cut,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (legal_lt _ hl),mul_zero]

theorem remove_bit (m : ℕ) (hm : 0 < m) :
    ∃ j, m.testBit j ∧ ∀ i, (m &&& (m-1)).testBit i =
      (m.testBit i && decide (i ≠ j)) := by
  induction m using Nat.div2Induction with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with h|h
    · obtain ⟨j,hj,he⟩ := ih hm (by omega)
      refine ⟨j+1,by rwa [Nat.testBit_add_one],?_⟩
      rintro (_|i)
      · simp [h]
      · rw [Nat.testBit_and, Nat.testBit_succ,Nat.testBit_succ,
          show (m-1)/2 = m/2-1 by omega,← Nat.testBit_and,he]
        simp
    · refine ⟨0,Nat.mod_two_eq_one_iff_testBit_zero.mp h,?_⟩
      rintro (_|i)
      · simp [show (m-1)%2=0 by omega]
      · rw [Nat.testBit_and,Nat.testBit_succ,Nat.testBit_succ,show (m-1)/2=m/2 by omega]
        simp

def indices (m : ℕ) := (range 30).filter fun i => m.testBit i

theorem collect_eq (f : ℕ → ℕ) (x n m : ℕ) (hm : m < 2^30) (h : (indices m).card ≤ n) :
    collect f x n m = ∑ i ∈ indices m, f (x ||| 2^i) := by
  induction n generalizing m with
  | zero =>
    have he : indices m = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he,sum_empty,collect]
  | succ n ih =>
    rw [collect]
    by_cases hz : m = 0
    · subst m; simp [indices]
    have hz' : Nat.beq m 0 = false := by simp [← Bool.not_eq_true,hz]
    rw [hz',Bool.cond_false]
    obtain ⟨j,hj,he⟩ := remove_bit m (Nat.pos_of_ne_zero hz)
    let r := m &&& (m-1)
    have hjm : j ∈ indices m := by
      have hu : 2^j < (2:ℕ)^30 := (Nat.ge_two_pow_of_testBit hj).trans_lt hm
      have : j < 30 := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp hu
      simp [indices,hj,this]
    have hr : indices r = (indices m).erase j := by
      ext i
      simp [indices,r,he]
      tauto
    have hd : m ^^^ r = 2^j := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor,he,Nat.testBit_two_pow]
      by_cases hi : i = j
      · subst i; simp [hj]
      · simp [hi,Ne.symm hi]
    change f (x ||| (m ^^^ r)) + collect f x n r = _
    rw [hd,ih r (Nat.and_le_left.trans_lt hm) (by rw [hr,card_erase_of_mem hjm]; omega),hr]
    exact Finset.add_sum_erase _ (fun i => f (x ||| 2^i)) hjm

theorem collect_sum (f : ℕ → ℕ) (x m : ℕ) (hm : m < 2^30) :
    collect f x 30 m = ∑ i ∈ indices m, f (x ||| 2^i) :=
  collect_eq f x _ _ hm (by
    exact (card_filter_le _ _).trans (by simp))

end XY.Square.Price
