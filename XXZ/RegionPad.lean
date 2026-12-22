module

public import XXZ.RegionTilt

/-!
# The probability cost of adding one preceding layer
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

omit [Fintype I] [Fintype J] in
theorem rename {E : I → X → Prop} (hw : ∀ x, 0 ≤ w x) (h : Rare w Z s E)
    {f : J → I} (hf : Function.Injective f) :
    Rare w Z s (fun j => E (f j)) := by
  intro A
  have hh := h (A.image f)
  rw [card_image_of_injective _ hf] at hh
  refine (event_mono hw ?_).trans hh
  intro x hx i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hx j hj

def cost := 2*(Tracks.tax Move+1+2*Real.log 2)

theorem cost_pos : 0 ≤ cost := by
  have h : 1 ≤ (Tracks.alphabet Move:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show Tracks.alphabet Move ≠ 0 by
      unfold Tracks.alphabet; positivity)
  unfold cost Tracks.tax
  linarith [Real.log_nonneg h,Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem pad_rare {A : X → Finset p.Blocks}
    (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (h : Rare w Z cost (fun i x => i ∈ A x)) :
    Rare w Z (Tracks.tax Move+1) (fun i x => i ∈ pad p (A x)) := by
  have h' := rename hw h (Equiv.addRight (arrow p none)).injective
  refine (Rare.either h h' hw hz cost_pos).restrict hw hz (by unfold cost; linarith) ?_
  intro i x hx
  exact (mem_filter.mp hx).2

end XY.Square.Region
