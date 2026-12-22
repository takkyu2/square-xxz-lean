module

public import XXZ.FrostChain

/-!
# Trace bound and thermal normalization for time-dependent tilted matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

variable [NeZero n]

theorem ring_bound (F : Fin n → Op X) (b : Fin n → ℝ)
    (h : ∀ i, ‖F i‖ ≤ Real.exp (b i)) :
    ‖∑ w : Fin n → Config X, ∏ i, F i (w i) (w (i+1))‖ ≤
      (Fintype.card (Config X):ℝ) * Real.exp (∑ i, b i) := by
  rw [ring_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Config X, Real.exp (∑ i, b i) := by
      simp_rw [Real.exp_sum]
      exact sum_le_sum fun x _ => (serial_diag F x).trans
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i))
    _ = _ := by simp

def top (t K : ℝ) (L : ℕ) := boxPressure t K (2*K) L * volume L

theorem lower (t K : ℝ) (L : ℕ) (hb : 0 < β) :
    Real.exp (β * top t K L) ≤ Crown.moment t K 0 β L := by
  have he := (Heat.cold t K (2*K) L hb).1
  change boxPressure t K (2*K) L ≤
    Real.log (Heat.Z β (hamiltonian t K (2*K) L)) / (β*volume L) at he
  rw [Crown.moment_zero,le_div_iff₀ (mul_pos hb (volume_pos L))] at he
  rw [← Real.le_log_iff_exp_le (Crown.moment_pos ..),top,mul_left_comm]
  exact he

theorem estimate (t K : ℝ) (L : ℕ) (hb : 0 < β) :
    (Fintype.card (Config (Site L)):ℝ) * Real.exp (β * top t K L + s) ≤
      Crown.moment t K 0 β L * Real.exp (volume L + s) := by
  have h : (Fintype.card (Config (Site L)):ℝ) ≤ Real.exp (volume L) := by
    simp only [Config,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,volume]
    rw [← mul_one (Fintype.card (Site L):ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [Real.exp_add,Real.exp_add,← mul_assoc,← mul_assoc,
    mul_comm (Crown.moment ..) (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h (lower t K L hb)
    (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le

end XY.Square.Frost
