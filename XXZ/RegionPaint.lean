module

public import XXZ.RegionForce

/-!
# Recoloring loops without changing the total particle number
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {A : Finset p.Blocks} {G : p.Blocks → Component u}

theorem Consistent.apply (h : Consistent ho p A u G) (f : Component u → Bool) :
    ∃ v : Film L N, Crown.Valid (turns u) v ∧ Prescribed p A u G f v ∧
      particle (dye ho (color u f 0)) = particle (dye ho (v 0)) := by
  choose φ hφ hfix using h.choose
  refine ⟨color (turns u) (f ∘ φ),valid_color _ _,?_,?_⟩
  · intro i x hx
    exact congrArg f (hφ (loopAt u (i,x)) (zone p i x) ⟨hx,(i,x),rfl,rfl⟩)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  change 2 * particle (paint ho (color (turns u) (f ∘ parent u)) 0) =
      2 * particle (paint ho (color (turns u) (f ∘ φ)) 0)
  rw [sign_expand,sign_expand]
  apply congrArg Int.cast
  refine sum_congr rfl fun r _ => ?_
  by_cases hw : winding ho (turns u) r 0 = 0
  · simp [hw]
  simp only [Function.comp_apply,hfix r hw]

end XY.Square.Region
