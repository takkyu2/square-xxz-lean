module

public import XXZ.RegionBlock

/-!
# Block locations along a temporal step and along a spatial bond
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

abbrev Move := Dir × Bool

def move (p : Layout L N) (i : p.Blocks) (a : Move) :=
  if a.2 then i + arrow p a.1 else i - arrow p a.1

theorem move_sym (p : Layout L N) : Tracks.RouteSym (move p) := by
  intro i d
  refine ⟨(d.1,!d.2),?_⟩
  cases d with | mk a b => cases b <;> simp [move]

def zone (p : Layout L N) (i : Fin N) (x : Site L) : p.Blocks :=
  (index p.t i,index p.x x.1,index p.y x.2)

omit [NeZero N] in
theorem zone_pos (p : Layout L N) (i : p.Blocks) (j : p.Inner) :
    zone p (p.pos i j).1 (p.pos i j).2 = i := by
  rw [zone,Layout.pos]
  exact Prod.ext (index_eq ..) (Prod.ext (index_eq ..) (index_eq ..))

theorem zone_time (p : Layout L N) (i : Fin N) (x : Site L) :
    zone p (i+1) x = zone p i x ∨ zone p (i+1) x = zone p i x + arrow p none := by
  rcases index_step p.t i with h|h
  · left; rw [zone,zone,h]
  right
  simp [zone,h,arrow]

theorem zone_edge (p : Layout L N) (i : Fin N) (e : Edge L) :
    zone p i (tip e) = zone p i e.1 ∨
    zone p i (tip e) = zone p i e.1 + arrow p (some e.2) := by
  rcases e with ⟨⟨x,y⟩,_|_⟩
  · rcases index_step p.x x with h|h
    · left; simp [zone,tip,project,step]; exact h
    right; simp [zone,tip,project,step,arrow]; exact h
  rcases index_step p.y y with h|h
  · left; simp [zone,tip,project,step]; exact h
  right; simp [zone,tip,project,step,arrow]; exact h

end XY.Square.Region
