module

public import XXZ.BrookCross

/-!
# Temporal fields with independent signs on the turn loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {A : Mark L N → Prop} {f : Mark L N → α}

structure BandTest (A : Mark L N → Prop) (f : Mark L N → α)
    (Q : Fin N → Site L → ℝ) (a : ℝ) : Prop where
  dimer : ∀ i, Dimer (Q i)
  bound : ∀ i x, |Q i x| ≤ a
  rest : ∀ i x, ¬A (i,x) → Q i x = 0
  label : ∀ i x j y, f (i,x) = f (j,y) → Q i x = Q j y

theorem frame_ok (ho : 2 ∣ L+3) (h : BandTest A f Q a) :
    Band (table ho (support A) (joins f) (seam f) Q 0) Q := by
  constructor
  · intro i x hx
    exact h.label _ _ _ _ (off_seam f hx).1
  · intro i x hx
    exact (off_seam f hx).2
  · intro i e he
    obtain ⟨h₁,h₂⟩ := no_turn ho A Q 0 he
    exact ⟨h.label _ _ _ _ h₁,h.label _ _ _ _ h₂⟩
  intro i e he
  obtain ⟨h₁,h₂⟩ := untouched ho A Q 0 he
  exact ⟨h.rest _ _ h₁,h.rest _ _ h₂⟩

end XY.Square.Brook
