module

public import XXZ.DockMoment

/-!
# Pointwise rare sets transported through a many-to-one map
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {E : I → X → Prop} {q : ℝ}

omit [Fintype Y] in
theorem route [DecidableEq Y] (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (he : Rare w Z s E)
    (f : I → Y) (q : ℝ) (h : ∀ A : Finset Y, ((univ.filter (fun i => f i ∈ A)).card:ℝ) ≤
      q*A.card) (ha : 0 ≤ a) :
    Rare w Z (a-Real.exp (a-s)*q)
      (fun y x => y ∈ (univ.filter (fun i => E i x)).image f) := by
  intro A
  let S := univ.filter (fun i => f i ∈ A)
  have hh (x : X) (hx : ∀ y ∈ A, y ∈ (univ.filter (fun i => E i x)).image f) :
      a*A.card ≤ a*(S.filter (fun i => E i x)).card := by
    have he : A ⊆ (S.filter (fun i => E i x)).image f := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hx y hy)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,hy⟩,(mem_filter.mp hi).2⟩,rfl⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((card_le_card he).trans card_image_le)) ha
  refine ((moment hw hz he S a).tail hw _ hh).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by unfold S; linear_combination Real.exp (a-s)*h A)) hz

end XY.Square.Dock
