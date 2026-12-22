module

public import XXZ.DecayTime
public import XXZ.Pauli

/-!
# Support and uniform norms of the full source Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {t K μ h E s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ}
  {X : Type} [Fintype X] {i j : X} {A B : Op X}

def term (t K μ h : ℝ) (i j : X) :=
  (-(t:ℂ)) • (hop i j + hop j i) + (K:ℂ) • (hop i i * hop j j) -
    ((μ:ℂ)/2) • hop i i - ((h:ℂ)/2) • sx i

def magnitude (t K μ : ℝ) := 2*|t|+|K|+|μ|+1

theorem positive (t K μ : ℝ) : 0 < magnitude t K μ := by unfold magnitude; positivity

theorem hop_le (i j : X) : ‖hop i j‖ ≤ 1 := by
  exact (norm_mul_le _ _).trans ((mul_le_mul (ladder_op_norm i true)
    (ladder_op_norm j false) (norm_nonneg _) zero_le_one).trans (by norm_num))

theorem term_le (hh : |h| ≤ 1) (t K μ : ℝ) (i j : X) :
    ‖term t K μ h i j‖ ≤ magnitude t K μ := by
  have h1 : ‖hop i j + hop j i‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith [hop_le i j,hop_le j i])
  have h2 : ‖hop i i * hop j j‖ ≤ 1 :=
    (norm_mul_le ..).trans ((mul_le_mul (hop_le i i) (hop_le j j) (norm_nonneg _) zero_le_one).trans
      (by norm_num))
  have h3 : ‖sx i‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith [ladder_op_norm i false,ladder_op_norm i true])
  unfold term magnitude
  refine (norm_sub_le ..).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  simp only [norm_smul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg t),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg K),
    mul_le_mul_of_nonneg_left (hop_le i i) (abs_nonneg μ),
    mul_le_mul_of_nonneg_left h3 (abs_nonneg h),hh,abs_nonneg μ]

def Touched (i j : X) (A : Op X) := ∀ B : Op X,
    (∀ b, Commute B (ladder i b)) → (∀ b, Commute B (ladder j b)) → Commute B A

theorem term_local (t K μ h : ℝ) (i j : X) : Touched i j (term t K μ h i j) := by
  intro B hi hj
  exact (((((hi true).mul_right (hj false)).add_right
    ((hj true).mul_right (hi false))).smul_right _).add_right
    ((((hi true).mul_right (hi false)).mul_right
      ((hj true).mul_right (hj false))).smul_right _)).sub_right
    (((hi true).mul_right (hi false)).smul_right _) |>.sub_right
      (((hi false).add_right (hi true)).smul_right _)

theorem split (t K μ h : ℝ) (L : ℕ) :
    fieldOp t K μ h L =
      ∑ x : Site L, ∑ b : Bool, term t K μ h x (x+project L (step b)) := by
  simp only [fieldOp,hamiltonian,interaction,densityBond,bond,hop_adj,XY.transverse,
    Fintype.sum_bool,term,sx,ladder_adj,Bool.not_false,Finset.smul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun x _ => by module

end XY.Square.Near
