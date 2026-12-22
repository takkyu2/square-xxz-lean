module

public import XXZ.FilmAttach

/-!
# Uniform size and positivity of both auxiliary ends
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


omit [DecidableEq X] in
theorem norm_smul {A : Mat X} {u c : ℝ} (h : NormBound A u) (hc : 0 ≤ c) :
    NormBound (c • A) (u*c) := by
  refine ⟨mul_nonneg h.1 hc, fun v => ?_⟩
  rw [Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (h.2 v) (sq_nonneg _)).trans_eq (by ring)

omit [DecidableEq X] in
theorem norm_zero {u : ℝ} (hu : 0 ≤ u) : NormBound (0 : Mat X) u := by
  refine ⟨hu,fun v => ?_⟩
  simp only [zero_mulVec,dotProduct_zero]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem norm_move (e : X ≃ Y) {A : Mat X} {u : ℝ} (h : NormBound A u) :
    NormBound (move e A) u := by
  rw [norm_gram] at h ⊢
  rw [show (move e A)ᴴ = move e Aᴴ by rfl,← map_mul,← map_neg,move_rayleigh]
  exact h

theorem norm_insert (e : X ≃ I × Y) [DecidableEq I] {A : Mat I} {u : ℝ}
    (h : NormBound A u) : NormBound (insert e A) u := by
  rw [Bath.insert,AlgHom.comp_apply,onLeft_eq]
  exact norm_move e.symm (h.left Y)

theorem norm_supply {u : ℝ} (hu : 0 ≤ u) (M : Data n) (h : ∀ d b a, NormBound (M d b a) u)
    (z : Fin n) (b : Bool) (i : Slots m) : NormBound (supply z M b i) u := by
  rcases i with ⟨p,a⟩
  by_cases hp : p ∈ Set.range (center z)
  · obtain ⟨s,rfl⟩ := hp
    rw [supply_at]
    exact norm_insert _ (h ..)
  rw [supply_none _ _ _ hp]
  exact norm_zero hu

theorem control {K A : Data n} (h : Tested K A) (z : Fin n) (b : Bool)
    {j : Weights} (hj : ∀ a, 0 ≤ j a) (m : ℕ) :
    Controlled (fun i => root j i) (cap m z j K A b) := by
  refine ⟨use_positive h z b hj m,?_,?_⟩
  · simp only [cap,root,Real.sq_sqrt (hj _),Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Rayleigh.sum
    intro i _
    exact (norm_smul (norm_supply (by norm_num) K
      (fun d b a => (h d b a).sizeK) z b i) (hj i.2)).lower
  · intro i
    exact norm_smul (norm_supply (by norm_num) A (fun d b a => (h d b a).sizeA) z b i)
      (Real.sqrt_nonneg _)

end SquareBand.Film
