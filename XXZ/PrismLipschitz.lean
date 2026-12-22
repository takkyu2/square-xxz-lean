module

public import XXZ.PrismTotal

/-!
# A finite Lipschitz test on the variable frequency functional
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins Bands.Factor

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

def slope (l : Terms) :=
  Dots.total l fun a => a.2.natAbs * exponent a.1

theorem slope_pow (hd : 0 ≤ d) (hu : d ≤ 1.001) (n : ℕ) (hn : n ≤ 5) :
    |d^n - 1| ≤ n * (1.005 * |d-1|) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hb : d^n ≤ 1.005 := by
      apply (pow_le_pow_left₀ hd hu n).trans
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.001) (show n ≤ 4 by omega)).trans
      norm_num
    have hc := ih (by omega)
    rw [pow_succ,show d^n*d-1=d^n*(d-1)+(d^n-1) by ring,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((n:ℝ)*_)]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg hd _)]
    exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) hc

theorem slope_term (D : Index) (w : World) (hd : 0 ≤ d) (hu : d ≤ 1.001)
    (l : Terms) (h : MBound l) :
    |suma l (mon D w d) - suma l (mon D w 1)| ≤ (slope l:ℝ) * (1.005 * |d-1|) := by
  induction l with
  | nil => simp [suma,slope]
  | cons a l ih =>
    have hh := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he : |mon D w d a.1 - mon D w 1 a.1| ≤ exponent a.1 * (1.005 * |d-1|) := by
      rw [mon,mon,one_pow,← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (face_bound D w _)).trans (slope_pow hd hu _ hh)
    simp only [suma,slope,total_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs] at ht ⊢
    rw [add_sub_add_comm,← mul_sub,add_mul,mul_assoc]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _)) ht

end XY.Square.Dots.Prism
