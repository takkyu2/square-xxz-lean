module

public import XXZ.Bridges
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Open-chain standing waves and their nonzero Slater determinant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Finset Real

variable {m : ℕ}

def angle (j : Fin m) : ℝ := (j.val+1:ℝ) * π / (2*(m:ℝ)+1)
def cost (j : Fin m) := 2 * cos (angle j)
def signal (n : ℕ) (j : Fin m) := sin ((n:ℝ)*angle j)
def oscillation (p : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => signal (p i) j
def slater (p : Fin m → ℕ) := (oscillation p).det

theorem angle_pos (j : Fin m) : 0 < angle j := by unfold angle; positivity

theorem angle_lt (j : Fin m) : angle j < π := by
  rw [angle,div_lt_iff₀ (by positivity),mul_comm π]
  exact mul_lt_mul_of_pos_right (by have := j.isLt; exact_mod_cast (by omega : j.val+1 < 2*m+1))
    pi_pos

theorem cost_inj : Function.Injective (cost (m := m)) := by
  apply StrictAnti.injective
  intro i j hij
  exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi (angle_pos i).le (angle_lt j).le
    (by unfold angle; gcongr; exact hij)) (by norm_num)

@[simp] theorem signal_zero (j : Fin m) : signal 0 j = 0 := by simp [signal]

@[simp] theorem signal_end (j : Fin m) : signal (H m+1) j = 0 := by
  have e : ((H m+1:ℕ):ℝ)*angle j = ((j.val+1:ℕ):ℝ)*π := by
    unfold angle H
    push_cast
    field_simp
  rw [signal,e,sin_nat_mul_pi]

theorem signal_step (n : ℕ) (j : Fin m) :
    signal n j + signal (n+2) j = signal (n+1) j * cost j := by
  simp only [signal,cost]
  push_cast
  conv_lhs =>
    arg 1
    rw [show (n:ℝ)*angle j = ((n:ℝ)+1)*angle j - angle j by ring,sin_sub]
  rw [show ((n:ℝ)+2)*angle j = ((n:ℝ)+1)*angle j + angle j by ring,sin_add]
  ring

theorem remove_frequencies (d : Fin m → ℝ)
    (h : ∀ n, n ≤ m → ∑ j, signal n j * d j = 0)
    (s : Finset (Fin m)) (n : ℕ) (hn : n+s.card ≤ m) :
    ∑ j, signal n j * d j * ∏ i ∈ s, (cost j - cost i) = 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using h n (by simpa using hn)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hn
    cases n with
    | zero => simp
    | succ n =>
      have he (j : Fin m) :
          signal (n+1) j * d j * ∏ k ∈ insert i s, (cost j-cost k) =
          signal n j * d j * ∏ k ∈ s, (cost j-cost k) +
          signal (n+2) j * d j * ∏ k ∈ s, (cost j-cost k) -
          cost i * (signal (n+1) j * d j * ∏ k ∈ s, (cost j-cost k)) := by
        rw [prod_insert hi]
        linear_combination -d j * (∏ k ∈ s, (cost j-cost k)) * signal_step n j
      simp_rw [he]
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,ih n (by omega),ih (n+2) (by omega),
        ih (n+1) (by omega)]
      ring

theorem slater_ne : slater (m := m) (fun i => i.val+1) ≠ 0 := by
  let A := oscillation (m := m) (fun i => i.val+1)
  change A.det ≠ 0
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro v w hv
  let d := v-w
  have hd : A *ᵥ d = 0 := by unfold d; rw [Matrix.mulVec_sub,hv,sub_self]
  have h (n : ℕ) (hn : n ≤ m) : ∑ j, signal n j * d j = 0 := by
    cases n with
    | zero => simp
    | succ n => exact congrFun hd ⟨n,hn⟩
  apply sub_eq_zero.mp
  funext i
  have he := remove_frequencies d h (univ.erase i) 1 (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; have := i.isLt; omega)
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by simp),mul_zero])] at he
  have hp : signal 1 i ≠ 0 := by
    simpa [signal] using (sin_pos_of_pos_of_lt_pi (angle_pos i) (angle_lt i)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (cost_inj he.symm))))).resolve_left hp

end XY.Square.Stripe
