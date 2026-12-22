module

public import Mathlib

/-!
# Extracting a polynomial value by differences on a quadratic mesh
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}

def weight (n j : ℕ) : ℝ := (-1:ℝ)^(2*n-j) * ((2*n).choose j)

def nodeAt (n j : ℕ) (δ : ℝ) := δ * ((j:ℝ)-n)^2

theorem mesh (hj : j ∈ (range (2*n+1)).erase n) (hd : 0 < δ) :
    δ ≤ nodeAt n j δ ∧ nodeAt n j δ ≤ δ*(n:ℝ)^2 := by
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have ht : (j:ℝ) ≤ 2*n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  constructor
  · apply le_mul_of_one_le_right hd.le
    rcases lt_or_gt_of_ne hne with h|h
    · have hq : (j:ℝ)+1 ≤ n := by exact_mod_cast h
      nlinarith
    · have hq : (n:ℝ)+1 ≤ j := by exact_mod_cast h
      nlinarith
  apply mul_le_mul_of_nonneg_left _ hd.le
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem kill (n : ℕ) (δ : ℝ) (hj : j < n) :
    ∑ i ∈ range (2*n+1), weight n i * (-nodeAt n i δ)^j = 0 := by
  have he := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ)
    (show 2*j < 2*n by omega)) (-(n:ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at he
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,nsmul_eq_mul,mul_one,Pi.zero_apply] at he
  apply Eq.trans _ (show (∑ i ∈ range (2*n+1),
    weight n i * (-(n:ℝ) + i)^(2*j)) * (-δ)^j = 0 from
      (congrArg (· * (-δ)^j) he).trans (zero_mul _))
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [nodeAt,← neg_mul,mul_pow,pow_mul,show -(n:ℝ) + i = (i:ℝ)-n by ring]
  ring

def jet (p : ℕ → ℝ) (n : ℕ) (s : ℝ) := ∑ k ∈ range n, (-s)^k * p k

theorem extrapolate (p : ℕ → ℝ) (hn : 0 < n) (hd : 0 < δ) (hc : 0 ≤ c)
    (hp : ∀ s, δ ≤ s → s ≤ δ*n^2 → |jet p n s| ≤ c) :
    |p 0| ≤ (2*n+1:ℝ) * c := by
  let w (i : ℕ) := weight n i * jet p n (nodeAt n i δ)
  have he : ∑ i ∈ range (2*n+1), w i = 0 := by
    simp only [w,jet,mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun k hk => by rw [← sum_mul,kill n δ (mem_range.mp hk),zero_mul]
  have hh (i : ℕ) : |weight n i| = (2*n).choose i := by simp [weight,abs_mul]
  have h0 : jet p n (nodeAt n n δ) = p 0 := by
    simp only [jet,nodeAt,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,neg_zero]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp
    exact fun i _ hi => by simp [hi]
  have ht := add_sum_erase _ w (mem_range.mpr (show n < 2*n+1 by omega))
  rw [he,← eq_neg_iff_add_eq_zero] at ht
  have hu : (n.centralBinom:ℝ)*|p 0| = |w n| := by
    unfold w
    rw [abs_mul,hh,h0]
    rfl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n.centralBinom by exact_mod_cast Nat.centralBinom_pos n)
  rw [hu,ht,abs_neg]
  apply (abs_sum_le_sum_abs ..).trans
  have hv : ∑ _i ∈ range (2*n+1), n.centralBinom*c = n.centralBinom*((2*n+1:ℝ)*c) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [← hv]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset n _) ?_)
  · intro i hi
    have hs := mesh hi hd
    unfold w
    rw [abs_mul,hh]
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom i n) (hp _ hs.1 hs.2)
      (abs_nonneg _) (by positivity)
  exact fun _ _ _ => by positivity

end XY.Square.SwapTail
