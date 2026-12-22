module

public import XXZ.SunLight

/-!
# Combining the four kinds of exceptional cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def demand := 4*(Region.cost+3)

theorem demand_pos : 0 ≤ demand := by unfold demand; linarith [Region.cost_pos]

variable {A : Tags p} {m e : ℝ} {W : Story L N → ℝ}

omit [NeZero N] in
theorem total_le {I : Type} {E : I → Story L N → Prop} (he : Rare W Z s E) :
    ∑ u, W u ≤ Z := by simpa [event] using he ∅

theorem together (hw : ∀ u, 0 ≤ W u) (hz : 0 ≤ Z)
    (h₁ : Rare W Z demand (fault m e A)) (h₂ : Rare W Z demand (busy p B))
    (h₃ : Rare W Z demand (fun _ : p.Blocks => fun u => ¬light δ c u))
    (h₄ : Rare W Z demand (escape A B m e δ c)) :
    Rare W Z Region.cost (fun i u => suspect p u (A u) i) := by
  have hg := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hp : 0 ≤ demand/2-2*Real.log 2 := by unfold demand;linarith [Region.cost_pos]
  have hq : Region.cost ≤ (demand/2-2*Real.log 2)/2-2*Real.log 2 := by unfold demand;linarith
  refine ((h₁.either h₂ hw hz demand_pos).either (h₃.either h₄ hw hz demand_pos)
    hw hz hp).restrict hw hz hq ?_
  intro i u hu
  by_contra hn
  have h := not_or.mp hn
  have hf := not_not.mp (not_or.mp h.1).1
  have hb := (not_or.mp h.1).2
  have hl := not_not.mp (not_or.mp h.2).1
  exact hu ⟨Classical.byContradiction fun he => (not_or.mp h.2).2 ⟨hl,hb,hf,he⟩,hf.onward⟩

end XY.Square.Sun
