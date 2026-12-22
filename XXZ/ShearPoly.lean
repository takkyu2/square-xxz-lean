module

public import XXZ.ShearAction

/-!
# The univariate amplitude of a configuration has no negative coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Finset Upper Upper.Generating Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}
  {X : Type} [Fintype X] {T : Finset X} {u v : Wave X} {A B : Op X} {i : X}

def raising (T : Finset X) (z : ℂ) := exp (z • lowering T)

theorem add_site (hi : i ∉ T) (z : ℂ) :
    raising (insert i T) z = (1 + z • ladder i false) * raising T z := by
  have he : Commute (z • ladder i false) (z • lowering T) := by
    apply Commute.smul_left
    apply Commute.smul_right
    apply Commute.sum_right
    intro j hj
    exact ladder_commute (by rintro rfl; contradiction) _ _
  rw [raising,show lowering (insert i T) = ladder i false + lowering T from sum_insert hi,
    smul_add,Matrix.exp_add_of_commute _ _ he,exp_nil (A:=z • ladder i false) (by
      simp only [Matrix.smul_mul,Matrix.mul_smul,ladder_nilpotent,smul_zero])]
  rfl

theorem poly_line (T : Finset X) : Upper.Line T.card (raising T) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty,show raising (∅ : Finset X) = fun _ => 1 by funext; simp [raising,lowering]]
    exact Upper.Line.const good_one
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,add_comm,funext (add_site hi)]
    have hl : Upper.Line 1 (fun z => 1 + z • ladder i false) := by
      simpa [signed] using!
        ladder_line i false (show (0:ℝ) ≤ 1 by norm_num)
    exact hl.mul ih

theorem run_zero (T : Finset X) (u : Wave X) : run T u 0 = u := by simp [run]

theorem run_rec (hi : i ∉ T) (u : Wave X) (z : ℂ) (σ : Config X) :
    run (insert i T) u z σ = run T u z σ +
      z * (if σ i = false then run T u z (Function.update σ i true) else 0) := by
  change (raising (insert i T) z *ᵥ u) σ = _
  rw [add_site hi,← mulVec_mulVec,add_mulVec,one_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,ladder_apply]
  rfl

theorem run_conj (hv : Plain u) (T : Finset X) (z : ℂ) (σ : Config X) :
    run T u (conj z) σ = conj (run T u z σ) := by
  induction T using Finset.induction_on generalizing σ with
  | empty => simp [run,lowering,hv σ]
  | @insert i T hi ih =>
    rw [run_rec hi,run_rec hi,map_add,map_mul,ih,ih]
    split <;> simp

theorem run_positive (hu : ∀ σ, 0 ≤ (u σ).re) (T : Finset X) (hs : 0 ≤ s) (σ : Config X) :
    (u σ).re ≤ (run T u s σ).re := by
  induction T using Finset.induction_on generalizing σ with
  | empty => simp [run,lowering]
  | @insert i T hi ih =>
    rw [run_rec hi,Complex.add_re,Complex.re_ofReal_mul]
    refine le_add_of_le_of_nonneg (ih σ) (mul_nonneg hs ?_)
    split
    · exact (hu _).trans (ih _)
    exact le_rfl

theorem run_deriv (u : Wave X) (T : Finset X) (σ : Config X) :
    HasDerivAt (fun z => run T u z σ) ((lowering T *ᵥ u) σ) 0 := by
  let f : Op X →ₗ[ℂ] ℂ :=
    { toFun := fun A => (A *ᵥ u) σ
      map_add' := fun A B => by rw [add_mulVec]; rfl
      map_smul' := fun c A => by rw [smul_mulVec]; rfl }
  have ht := (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt (0:ℂ)
    (hasDerivAt_exp_smul_const (lowering T) (0:ℂ))
  rw [zero_smul,exp_zero,one_mul] at ht
  exact ht

end XY.Square.Shear
