module

public import XXZ.TideBend

/-!
# Lifting the complete oriented loop one transition at a time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem next_move (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :
    Can ho z (Coil.forward ho u z) := by
  obtain ⟨⟨i,x⟩,rfl⟩ := (input L N ho).surjective z
  change Can ho (enter ho i x) (Coil.forward ho u (enter ho i x))
  rw [forward_at]
  cases u i with
  | none => exact straight ..
  | some m =>
    rcases m with ⟨e,_|_⟩
    · exact straight ..
    simp only [Coil.across]
    by_cases hx : incident e x
    · rcases hx with rfl|rfl
      · rw [Equiv.swap_apply_left]; exact (bend ho i e).1
      rw [Equiv.swap_apply_right]; exact (bend ho i e).2
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) (fun h => hx (.inr h))]
    exact straight ..

def vector (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :=
  (next_move ho u z).choose

theorem hop (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :
    Hop ho z (Coil.forward ho u z) (vector ho u z) :=
  (next_move ho u z).choose_spec

end XY.Square.Tide
