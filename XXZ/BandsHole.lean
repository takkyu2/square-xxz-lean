module

public import XXZ.BandsMesh
public import XXZ.BandsSmall

/-!
# A discrete shell bound all the way to the zero momentum cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}

theorem shell_sum (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k, 1/((max i j:ℕ)+1:ℝ) ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (n:=k),sum_add_distrib]
    have ha : ∑ i ∈ range k, (1:ℝ)/((max i k:ℕ)+1:ℝ) ≤ 1 := by
      apply le_trans (b:=∑ _ ∈ range k, (1:ℝ)/(k+1))
      · exact sum_le_sum fun i _ => by gcongr; exact le_max_right ..
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    have hb : (∑ j ∈ range k, (1:ℝ)/((max k j:ℕ)+1:ℝ)) + (1:ℝ)/((max k k:ℕ)+1:ℝ) ≤ 1 := by
      rw [← sum_range_succ]
      apply le_trans (b:=∑ _ ∈ range (k+1), (1:ℝ)/(k+1))
      · exact sum_le_sum fun i _ => by gcongr; exact le_max_left ..
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_succ]
    linarith only [ih,ha,hb]

theorem point_inv (hn : 0 < n) (c d : Bool) (i j : ℕ) :
    1/max (point n c i) (point n d j) ≤ (2*n:ℝ) * (1/((max i j:ℕ)+1:ℝ)) := by
  let v := max (node c i) (node d j)
  have hv : max i j ≤ v := by unfold v node; split_ifs <;> omega
  have he : max (point n c i) (point n d j) = (v:ℝ) / n := by
    unfold v point
    rw [Nat.cast_max,max_div_div_right (by positivity)]
  rw [he]
  by_cases h : v = 0
  · rw [h,Nat.cast_zero,zero_div,div_zero]
    positivity
  have hr : 0 < (v:ℝ) := by positivity
  have hz : ((max i j:ℕ):ℝ)+1 ≤ 2*(v:ℝ) := by
    exact_mod_cast (show max i j + 1 ≤ 2*v by omega)
  field_simp
  nlinarith only [hz,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

theorem low_sum (hn : 0 < n) (k : ℕ) (c d : Bool) :
    ∑ i ∈ range k, ∑ j ∈ range k, 1/max (point n c i) (point n d j) ≤ 4*(n:ℝ)*k := by
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => point_inv hn c d i j)
  simp only [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (shell_sum k) (Nat.cast_nonneg (α:=ℝ) n)]

end XY.Square.Bands
