module

public import XXZ.DawnHalf

/-!
# Two steps project to one step even across a periodic seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {x y : Facet.Partition N}

theorem narrow.two (h : narrow x y) (i : Fin x.count) :
    h.up (i+1+1) = h.up i+1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot h.count).surjective i
  have hz : slot h.count (1,0) = 1+1 := by
    exact (pin_one h.tray).trans (two_nsmul _)
  rw [add_assoc,add_comm _ (1+1),← hz,slot_add]
  exact (h.up_down _ b).trans (by rw [add_comm]; exact congrArg (·+1) (h.up_down a b).symm)

theorem narrow.one (h : narrow x y) {i j : Fin x.count} (hi : near i j) :
    near (h.up i) (h.up j) := by
  have hx (k : Fin x.count) : h.up (k+1) = h.up k ∨ h.up (k+1) = h.up k+1 :=
    index_step h.tray k
  rcases hi with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact (hx _).elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
  exact (hx _).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h.symm))

theorem narrow.join (h : narrow x y) {i j k : Fin x.count} (a : near i j) (b : near j k) :
    near (h.up i) (h.up k) := by
  rcases a with rfl|a|a
  · exact h.one b
  all_goals rcases b with rfl|b|b
  · exact h.one (Or.inr (Or.inl a))
  · exact Or.inr (Or.inl (by rw [← b,← a,h.two]))
  · exact Or.inl (congrArg _ (add_right_cancel (a.trans b.symm)))
  · exact h.one (Or.inr (Or.inr a))
  · exact Or.inl (congrArg _ (a.symm.trans b))
  exact Or.inr (Or.inr (by rw [← a,← b,h.two]))

end XY.Square.Dawn
