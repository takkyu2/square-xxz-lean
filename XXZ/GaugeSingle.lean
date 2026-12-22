module

public import XXZ.GaugeMatrix

/-!
# Two-sided bounds for the weighted elementary moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Index ι} {w : Index ι → ℝ}
  {p B : ℝ} {v : Coeff ι}

def Both (M : Mat ι) (a : ℝ) := ‖M‖ ≤ a ∧ ‖Mᵀ‖ ≤ a

theorem Both.sum {J : Type} {s : Finset J} {M : J → Mat ι} {c : J → ℝ}
    (h : ∀ i ∈ s, Both (M i) (c i)) : Both (∑ i ∈ s, M i) (∑ i ∈ s, c i) := by
  constructor
  · exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).1)
  rw [transpose_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).2)

theorem Both.smul {M : Mat ι} {c : ℝ} (h : Both M c) (z : ℂ) :
    Both (z • M) (‖z‖ * c) := by
  unfold Both
  rw [transpose_smul,norm_smul,norm_smul]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (norm_nonneg _),mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩

theorem weighted_cr {F : Index ι} (hw : ∀ A, 0 < w A) (hp : 0 ≤ p)
    (hf : ∀ A, w (A ∪ F) ≤ w A * p) : Both (scale w hw (create F)) p := by
  have he (A C : Index ι) :
      ‖scale w hw (create F) A C‖ ≤ if Disjoint A F ∧ A ∪ F = C then p else 0 := by
    rw [scaled,create,of_apply]
    split_ifs with h
    · rw [norm_one,one_mul,← h.2,div_le_iff₀ (hw _),mul_comm]
      exact hf _
    · simp
  constructor
  · apply op_cap hp
    intro A
    refine (sum_le_sum (fun C _ => he A C)).trans ?_
    by_cases h : Disjoint A F <;> simp [h,hp]
  apply op_cap hp
  intro C
  simp only [transpose_apply]
  refine (sum_le_sum (fun A _ => he A C)).trans ?_
  rw [sum_eq_single_of_mem (C \ F) (mem_univ _)]
  · split <;> simp [hp]
  intro A _ hn
  apply ite_eq_right
  rintro ⟨h,rfl⟩
  exact hn (union_sdiff_cancel_right h).symm

theorem weighted_fl (D : ι → Index ι) (e : ι) (hw : ∀ A, 0 < w A)
    (he : ∀ A, w (A ∆ D e) = w A) : Both (scale w hw (flip D e)) 1 := by
  have hh : scale w hw (flip D e) = flip D e := by
    ext A C
    change flip D e A C * ((w C:ℂ) / (w A:ℂ)) = _
    simp only [flip,of_apply]
    split_ifs with h
    · rw [← h.2,he,div_self (by exact_mod_cast (hw A).ne'),mul_one]
    · simp
  rw [hh]
  refine ⟨flip_le _ _,op_le _ ?_⟩
  intro A
  rw [sum_eq_single_of_mem (A ∆ D e) (mem_univ _)]
  · rw [transpose_apply,flip,of_apply]
    split <;> simp
  intro C _ hn
  rw [transpose_apply,flip,of_apply]
  have h : C ∆ D e ≠ A := by
    rintro rfl
    exact hn (symmDiff_symmDiff_cancel_right _ _).symm
  simp [h]

end XY.Square.Walls
