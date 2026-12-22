module

public import XXZ.BandsQuick

/-!
# Seven finite Fourier tests and a common interpolation error denominator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

abbrev Chart := ℕ → ℕ → ℕ → ℤ

def program (C : Chart) : Program := fun k =>
  { toFun := fun h => (∑ i ∈ range 26, ∑ j ∈ range 26, (C k i j:ℝ)*h (i,j)) / unitPrice
    map_add' := by
      intro f g
      simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc',mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring }

def errBase (n : ℕ) := 20*(28*2^n)^5
def errDen (n : ℕ) := 2^68*(errBase n)^2
def errHarm (i : ℕ) := (22*i)^5
def errNum (n i j : ℕ) :=
  ((errHarm i + errHarm j)*errBase n + errHarm i*errHarm j)*2^68 + (errBase n)^2

theorem unit_pos : (0:ℝ) < unitPrice := by unfold unitPrice; positivity
theorem err_pos (n : ℕ) : (0:ℝ) < errBase n := by unfold errBase; positivity
theorem err_den_pos (n : ℕ) : (0:ℝ) < errDen n := by
  have := err_pos n
  unfold errDen
  push_cast
  positivity

theorem slack_eq (n i : ℕ) : slack (2^n) i = (errHarm i:ℝ)/errBase n := by
  simp only [slack,Int.natAbs_natCast,errHarm,errBase]
  push_cast
  field_simp

theorem allowance_eq (n i j : ℕ) :
    allowance (2^n) (i,j) + 1/2^68 = (errNum n i j:ℝ)/errDen n := by
  simp only [allowance,slack_eq,errNum,errDen]
  push_cast
  have := err_pos n
  field_simp
  ring

def burden (C : Chart) (n k : ℕ) :=
  ∑ i ∈ range 26, ∑ j ∈ range 26, (C k i j).natAbs * errNum n i j

theorem bound_test {C : Chart} {e : ℕ} {s : Slot}
    (he : burden C n s ≤ e*errDen n) :
    Restricted (program C s) 25 (fun z => allowance (2^n) z + 1/2^68) (e/unitPrice) := by
  intro h hh
  change |(∑ i ∈ range 26, ∑ j ∈ range 26, (C s i j:ℝ)*h (i,j)) / unitPrice| ≤ _
  rw [abs_div,abs_of_pos unit_pos]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  rw [← mul_le_mul_iff_left₀ (err_den_pos n)]
  refine le_trans ?_ (show (burden C n s:ℝ) ≤ (e:ℝ)*errDen n by exact_mod_cast he)
  simp only [burden,Nat.cast_sum,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (err_den_pos n).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (err_den_pos n).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hbox : Boxed 25 (i,j) := by
    simp only [Boxed,Int.natAbs_natCast]
    simp only [mem_range] at hi hj
    omega
  have h₁ := hh (i,j) hbox
  simp only [allowance_eq] at h₁
  rw [abs_mul,mul_assoc,← Int.cast_natCast (C s i j).natAbs,Int.natCast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (err_den_pos n)).mp h₁) (abs_nonneg _)

end XY.Square.Bands.Ledger
