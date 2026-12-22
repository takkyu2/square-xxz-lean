module

public import XXZ.CrossingPool

/-!
# Controlling all crossing orders by a geometric series
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}

theorem choose_exp (hk : 0 < k) (hd : d ≤ k) :
    (d/(k:ℝ))^d * k.choose d ≤ 3^d := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h₁ := single_le_sum (f:=fun j => (d/(k:ℝ))^j * 1^(k-j) * (k.choose j:ℝ))
    (fun _ _ => by positivity) (show d ∈ range (k+1) by simp [hd])
  rw [← add_pow,one_pow,mul_one] at h₁
  apply h₁.trans
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k).trans
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne',← mul_one (d:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

theorem choose_cost (hk : 0 < k) (hd : d ≤ k) (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t)
    (hh : 12*k*t ≤ a) :
    (k.choose d:ℝ)*a^(k-d)*(d*t)^d ≤ a^k*(1/4:ℝ)^d := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have he := mul_le_mul_of_nonneg_right (choose_exp hk hd)
    (show 0 ≤ a^(k-d) * ((k:ℝ)*t)^d by positivity)
  rw [show ((d:ℝ)/k)^d * k.choose d * (a^(k-d)*((k:ℝ)*t)^d) =
      (k.choose d:ℝ)*a^(k-d)*(d*t)^d by
        rw [show (d:ℝ)*t = d/k*(k*t) by field_simp,mul_pow ((d:ℝ)/k)]
        ring] at he
  apply he.trans
  have hh' : (3*(k*t))^d ≤ (a*(1/4))^d :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hh]) _
  rw [show a^k*(1/4)^d = a^(k-d)*(a*(1/4))^d by
    rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]]
  exact (show (3:ℝ)^d*(a^(k-d)*(k*t)^d) = a^(k-d)*(3*(k*t))^d by
    rw [mul_pow]; ring).trans_le (mul_le_mul_of_nonneg_left hh' (by positivity))

theorem quarter_sum (n : ℕ) : ∑ i ∈ range n, (1/4:ℝ)^(i+1) ≤ 1/2 := by
  simp only [pow_succ]
  rw [← Finset.sum_mul,geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
  rw [show (1/4:ℝ)-1 = -(3/4) by norm_num,div_neg]
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n]

theorem cast_right (A : Op Y) (n : ℕ) : A * (n : Op Y) = (n:ℂ) • A := by
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul, Nat.cast_comm]

theorem add_count (hc : Commute A B) (k : ℕ) :
    (A+B)^k = ∑ d ∈ range (k+1), (k.choose d:ℂ) • (A^d * B^(k-d)) := by
  rw [hc.add_pow]
  exact sum_congr rfl fun _ _ => cast_right ..

end XY.Square.Crossing
