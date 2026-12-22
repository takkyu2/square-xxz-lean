module

public import XXZ.CohortLane

/-!
# Decoding bounded coefficients by a single bit mask
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

def bottom := 2^102
def cover : ℕ → ℕ
  | 0 => 0
  | k+1 => (2^103-1) + 2^128 * cover k

def bias : ℕ → ℕ
  | 0 => 0
  | k+1 => bottom + 2^128 * bias k

def readAt (z k : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.land (Nat.shiftRight z (Nat.mul 128 k)) (2^103-1))) (Int.ofNat bottom)

def packet (n z : ℕ) : Report :=
  ⟨true, Int.sub (Int.ofNat (Nat.land z (cover n))) (Int.ofNat (bias n)), Nat.mul n bottom⟩

theorem unfold_cover (z k : ℕ) :
    (z &&& cover (k+1)) = (z &&& (2^103-1)) + 2^128 * ((z >>> 128) &&& cover k) := by
  have ht : 2^103-1 < (2:ℕ)^128 := by decide
  have h0 : cover (k+1) % 2^128 = 2^103-1 := by
    rw [cover,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  have h1 : cover (k+1) >>> 128 = cover k := by
    rw [Nat.shiftRight_eq_div_pow,cover,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ht,zero_add]
  have v := Nat.mod_add_div (z &&& cover (k+1)) (2^128)
  rw [Nat.and_mod_two_pow,h0,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,h1,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 103≤128)),
    ← Nat.and_two_pow_sub_one_eq_mod] at v
  exact v.symm

theorem read_succ (z i : ℕ) : readAt (z >>> 128) i = readAt z (i+1) := by
  have h : 128 * (i+1) = 128 + 128*i := by omega
  change ((Int.ofNat ((z >>> 128 >>> (128*i)) &&& (2^103-1)):ℤ)-↑bottom) =
    ((Int.ofNat ((z >>> (128*(i+1))) &&& (2^103-1)):ℤ)-↑bottom)
  rw [h,Nat.shiftRight_add]

theorem packet_step (z k : ℕ) :
    (packet (k+1) z).out = readAt z 0 + radix * (packet k (z >>> 128)).out := by
  change (↑(z &&& cover (k+1)):ℤ) - ↑(bias (k+1)) =
    ((Int.ofNat ((z >>> 0) &&& (2^103-1)):ℤ)-↑bottom) +
    radix * ((Int.ofNat ((z >>> 128) &&& cover k):ℤ) - ↑(bias k))
  rw [unfold_cover,bias,Nat.shiftRight_zero]
  simp only [show ∀ v, Int.ofNat v = (v:ℤ) from fun _ => rfl]
  push_cast
  unfold radix
  ring

theorem packet_next (z k : ℕ) :
    (packet (k+1) z).out = (packet k z).out + readAt z k * radix^k := by
  induction k generalizing z with
  | zero =>
    rw [packet_step]
    simp [packet,cover,bias,show ∀ x y, Int.sub x y = x-y from fun _ _ => rfl]
  | succ k ih =>
    rw [packet_step,packet_step z k,ih,read_succ,pow_succ]
    ring

theorem own_packet (hi : i < n) (z) : Owns n i (packet n z) (readAt z i:ℝ) := by
  suffices ∀ k ≤ n, Owns n i (packet k z) (if i < k then (readAt z i:ℝ) else 0) by
    simpa [hi] using this n le_rfl
  intro k hk
  induction k with
  | zero =>
    have he : packet 0 z = blank := by
      simp [packet,blank,cover,bias,show ∀ x y, Int.sub x y = x-y from fun _ _ => rfl]
    rw [he,ite_eq_right (by omega)]
    exact own_nil
  | succ k ih =>
    have h := (ih (by omega)).add (own_digit (n:=n) (k:=k) hk i (readAt z k))
    have he : (if i < k then (readAt z i:ℝ) else 0) +
        (if k=i then (readAt z k:ℝ) else 0) = (if i < k+1 then (readAt z i:ℝ) else 0) := by
      split_ifs <;> first | omega | simp_all
    rw [he] at h
    intro q j ok
    obtain ⟨l,hl,hc,hv⟩ := h q j rfl
    refine ⟨l,?_,le_trans hc ?_,hv⟩
    · rw [← hl]
      change (packet (k+1) z).out * up (n*j) =
        ((packet k z).out + readAt z k * up k) * up (n*j)
      rw [packet_next,up_eq k]
    · change k * bottom + (readAt z k).natAbs ≤ (k+1) * bottom
      rw [add_mul,one_mul]
      have hz : (z >>> (128*k)) &&& (2^103-1) ≤ 2^103-1 := Nat.and_le_right
      change k * bottom + ((Int.ofNat ((z >>> (128*k)) &&& (2^103-1)):ℤ) - ↑bottom).natAbs ≤ _
      rw [show ∀ v, Int.ofNat v = (v:ℤ) from fun _ => rfl]
      unfold bottom
      omega

end XY.Square.Dots.Cohort
