module

public import XXZ.DikeDimer

/-!
# Every endpoint of a local transition is inside the padding
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

theorem near_tip (e : Edge L) :
    Region.near (k:=L+3) e.1.1 (tip e).1 ∧ Region.near (k:=L+3) e.1.2 (tip e).2 := by
  rcases e with ⟨x,_|_⟩
  · have ht : tip (x,false) = (x.1+1,x.2) := by ext <;> simp [tip,XY.step,project]
    rw [ht]
    exact ⟨.inr (.inl rfl),.inl rfl⟩
  have ht : tip (x,true) = (x.1,x.2+1) := by ext <;> simp [tip,XY.step,project]
  rw [ht]
  exact ⟨.inl rfl,.inr (.inl rfl)⟩

theorem pair_near {j : Fin N} (ht : Region.near i j)
    (hx : incident e x) (hy : incident e y) : Nearby (i,x) (j,y) := by
  refine ⟨ht,?_⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨.inl rfl,.inl rfl⟩
  · exact near_tip e
  · have h := near_tip e
    simp only [Region.near] at h ⊢
    grind
  exact ⟨.inl rfl,.inl rfl⟩

theorem nearby {j : Fin N} (ht : Region.near i j) (x : Site L) :
    Nearby (i,x) (j,x) := ⟨ht,.inl rfl,.inl rfl⟩

end XY.Square.Dike
