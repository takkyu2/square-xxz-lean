module

public import XXZ.SleetOnce

/-!
# Exponential cost of an arbitrary bounded temporal test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

def flux (ho : 2 ∣ L+3) (p : Mark L N → ℝ) (v : Film L N) :=
  ∑ q, p q * diff ho (tick L N) v q

theorem past (ho : 2 ∣ L+3) (p : Mark L N → ℝ) (v : Film L N) :
    flux ho p v = clock ho (fun i x => p (i,x)) v := by
  simp only [flux,clock,Fintype.sum_prod_type,diff,mark,tick,Prod.fst_add,Prod.snd_add,add_zero]

theorem normal (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (n L : ℕ) [NeZero n] :
    0 ≤ Crown.moment t K 0 β L := by
  rw [← zero_sum ht hk hb L n]
  exact sum_nonneg fun v _ => cycle_nn ht hk (dtpos hb n).le v

theorem time_cost (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hc : 128*t ≤ C)
    (hy : y ≤ 1/8) (ho : 2 ∣ L+3) (p : Mark L N → ℝ) (hp : ∀ i, |p i| ≤ 2*y) :
    Cost (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C y) (flux ho p) := by
  have hd := dtpos hb N
  have hl (i x) : |p (i,x)| ≤ 1/4 := by linarith [hp (i,x)]
  have he := clock_moment ho ht hk hd (fun i x => p (i,x)) hl
  rw [time_total] at he
  simp only [Cost,Frost.law,past]
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (normal ht hk hb N L))
  have hu : ∑ i, ∑ x, (p (i,x))^2 ≤ N * (volume L * (2*y)^2) := by
    have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
      (fun x _ => pow_le_pow_left₀ (abs_nonneg _) (hp (i,x)) 2))
    simpa only [sq_abs,sum_const,card_univ,nsmul_eq_mul,volume,Fintype.card_fin] using! hh
  unfold price
  apply add_le_add_right
  calc
    _ ≤ dt N*β*(32*t*(N*(volume L*(2*y)^2))) := by gcongr
    _ = β * volume L * (128*t*y^2) := by
      linear_combination (128*t * volume L * y^2) * time_total β N
    _ ≤ _ := by have := volume_pos L; gcongr

end XY.Square.Sleet
