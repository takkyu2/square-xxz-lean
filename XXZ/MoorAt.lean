module

public import XXZ.MoorSpace

/-!
# Locating the turn when the path approaches from above
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero z] [NeZero H] {h : p.t.width=z*H} {x : Site L} {e : Edge L}

theorem touch (hp : Sleet.Fits p n B) (hn : 0 < n) (hb : 2 ≤ B)
    (hx : Spar.touches x e) (he : u i = some (e,true)) :
    active p (zone p i x) u i := by
  obtain ⟨a,ha,he'⟩ := hx
  exact ⟨_,he,nearby hp hn hb ha (.inr ⟨_,he',.inl rfl⟩) i⟩

theorem previous (p : Layout L N) (i : Fin N) (x : Site L) :
    Region.Close p (zone p (i+1) x) (zone p i x) := by
  refine ⟨?_,.inl rfl,.inl rfl⟩
  rcases index_step p.t i with h|h
  · exact .inl h
  exact .inr (.inr h.symm)

def localClear (h : p.t.width=z*H) (j : p.Blocks) (u : Story L N) :=
  ∀ k, Region.Close p j k → clear h k u

theorem locate (ha : active p (zone p i x) u i) {k : Fin N}
    (hk : k=i ∨ k=i+1) (hc : localClear h (zone p k x) u) :
    zone p i x = zone p k x := by
  rcases hk with rfl|rfl
  · rfl
  have he := (hc _ (previous p i x)).same rfl ha
  exact Prod.ext he.symm rfl

end XY.Square.Moor
