module

public import XXZ.Grid

/-!
# The diagonal budget counts internal edges with both ends vacant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset Diag

def degree (i : ℕ) := Nat.land 15 (Nat.shiftRight 0x023320244442344443244442023320 (Nat.mul i 4))

def incidence (i : ℕ) (e : Edge) : ℕ :=
  (if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0)

def amount (a y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => amount a y n + if y.testBit n then degree (a+n) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
theorem chunk_values : ∀ y : Fin 1024, box0 y = amount 0 y 10 ∧
    box1 y = amount 10 y 10 ∧ box2 y = amount 20 y 10 := by decide +kernel

set_option maxHeartbeats 200000000 in
theorem incidence_degree : ∀ i : I, degree i = ∑ e ∈ frame, incidence i e := by
  decide +kernel

def contribution (x i : ℕ) := if x.testBit i then degree i else 0

theorem amount_sum (a x n : ℕ) (h : n ≤ 10) :
    amount a ((x >>> a) &&& 1023) n = ∑ i ∈ range n, contribution x (a+i) := by
  induction n with
  | zero => simp [amount]
  | succ n ih =>
    rw [amount,ih (by omega),sum_range_succ,contribution,Nat.testBit_and,Nat.testBit_shiftRight]
    have he := Nat.testBit_two_pow_sub_one 10 n
    change (1023 : ℕ).testBit n = _ at he
    simp only [he,decide_eq_true (show n<10 by omega),Bool.and_true]

theorem ten_bit (x : ℕ) : x &&& 1023 < 1024 :=
  Nat.and_le_right.trans_lt (by decide)

theorem covered_eq (x : ℕ) :
    covered x = ∑ i ∈ range 30, contribution x i := by
  have h₀ := (chunk_values ⟨x &&& 1023,ten_bit x⟩).1
  have h₁ := (chunk_values ⟨(x >>> 10) &&& 1023,ten_bit _⟩).2.1
  have h₂ := (chunk_values ⟨(x >>> 20) &&& 1023,ten_bit _⟩).2.2
  have hv (a y : ℕ) (hy : y = x >>> a) :
      amount a (y &&& 1023) 10 = ∑ i ∈ range 10, contribution x (a+i) := by
    rw [hy,amount_sum _ _ _ le_rfl]
  change box0 (x &&& 1023) = amount 0 (x &&& 1023) 10 at h₀
  change box1 ((x >>> 10) &&& 1023) = amount 10 ((x >>> 10) &&& 1023) 10 at h₁
  change box2 ((x >>> 20) &&& 1023) = amount 20 ((x >>> 20) &&& 1023) 10 at h₂
  have b₀ (y : ℕ) : box0 (y &&& 1023) = box0 y := by
    simp only [box0,show ∀ z, Nat.land (z &&& 1023) 1023 = Nat.land z 1023 from
      fun z => show (z &&& 1023) &&& 1023 = z &&& 1023 by rw [Nat.and_assoc,Nat.and_self]]
  have b₁ (y : ℕ) : box1 (y &&& 1023) = box1 y := by
    simp only [box1,show ∀ z, Nat.land (z &&& 1023) 1023 = Nat.land z 1023 from
      fun z => show (z &&& 1023) &&& 1023 = z &&& 1023 by rw [Nat.and_assoc,Nat.and_self]]
  have b₂ (y : ℕ) : box2 (y &&& 1023) = box2 y := by
    simp only [box2,show ∀ z, Nat.land (z &&& 1023) 1023 = Nat.land z 1023 from
      fun z => show (z &&& 1023) &&& 1023 = z &&& 1023 by rw [Nat.and_assoc,Nat.and_self]]
  rw [b₀,hv 0 x (by simp)] at h₀
  rw [b₁,hv 10 _ rfl] at h₁
  rw [b₂,hv 20 _ rfl] at h₂
  change box0 x + (box1 (x >>> 10) + box2 (x >>> 20)) = _
  rw [h₀,h₁,h₂,← add_assoc,show 30=20+10 by rfl,sum_range_add,show 20=10+10 by rfl,
    sum_range_add]
  simp

def occupied (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

theorem covered_frame (x : ℕ) : covered x =
    ∑ e ∈ frame, (occupied x e.1 + occupied x e.2) := by
  rw [covered_eq]
  have hd (i : ℕ) (hi : i ∈ range 30) :
      contribution x i = ∑ e ∈ frame, occupied x i * incidence i e := by
    rw [← mul_sum,← show degree i = ∑ e ∈ frame, incidence i e from
      incidence_degree ⟨i,mem_range.mp hi⟩,contribution,occupied]
    split <;> simp
  rw [sum_congr rfl hd,sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr,_⟩ := near_props (frame_iff.mp he)
  simp [incidence,mul_add,sum_add_distrib,smallP hl,smallP hr]

theorem covered_le {x : ℕ} (h : legal x) : covered x ≤ 41 := by
  rw [covered_frame]
  have he : ∑ _ ∈ frame, (1:ℕ) = 41 := by simp [frame_count]
  rw [← he]
  apply sum_le_sum
  intro e he
  cases hx : x.testBit e.1
  · simp [occupied,hx]; split <;> omega
  · simp [occupied,hx,illegal_pair h (frame_iff.mp he) hx]

end XY.Square.Price
