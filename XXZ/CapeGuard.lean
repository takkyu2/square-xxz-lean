module

public import XXZ.CapeConstant

/-!
# Constancy away from a change of sign
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : Brook.Loop u} {A : q.Blocks → Prop} {g : q.Blocks → Bool}
  {f : p.Blocks → Bool} {s : Tower k p q} {b : Brook.Loop u → Bool}

def Guard (q : Layout L N) (A : q.Blocks → Prop) (g : q.Blocks → Bool)
    (u : Story L N) (b : Brook.Loop u → Bool) :=
  ∀ z y, A (loc q z) → ¬A y → Link q (loc q z) y → b (loopAt u z) = g (loc q z)

def err (q : Layout L N) (A : q.Blocks → Prop) (g : q.Blocks → Bool)
    (c : Bool) (z : Mark L N) :=
  if A (loc q z) then Facet.val c - Facet.val (g (loc q z)) else 0

theorem linked_same {x y : q.Blocks} (h : Link q x y) (hx : A x) (hy : A y)
    (hn : x ∉ Reef.border q A g) : g x = g y := by
  by_contra hne
  rcases h with rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · exact hne rfl
  · exact hn (Reef.in_border q A g _ d ⟨hx,hy,hne⟩).1
  exact hn (Reef.in_border q A g _ d ⟨hy,hx,Ne.symm hne⟩).2

theorem err_link (h : Guard q A g u b) (hx : loopAt u z = l) (hy : loopAt u z' = l)
    (hn : loc q z ∉ Reef.border q A g) (he : Link q (loc q z) (loc q z')) :
    err q A g (b l) z = err q A g (b l) z' := by
  unfold err
  by_cases hi : A (loc q z) <;> by_cases hj : A (loc q z')
  · rw [ite_eq_left hi,ite_eq_left hj,linked_same he hi hj hn]
  · simp [hi,hj,← hx,h _ _ hi hj he]
  · simp [hi,hj,← hy,h _ _ hj hi he.flip]
  simp [hi,hj]

end XY.Square.Cape
