module

public import XXZ.HarborLoose

/-!
# Spatial and temporal coordinates within a cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

abbrev Plot (p : Layout L N) := Fin p.x.width × Fin p.y.width

def land (p : Layout L N) (i : p.Blocks) (z : Plot p) : Site L :=
  (slot p.x.size (i.2.1,z.1),slot p.y.size (i.2.2,z.2))

def ground (p : Layout L N) (i : p.Blocks) : Finset (Site L) :=
  univ.image (land p i)

def tickAt (p : Layout L N) (i : p.Blocks) (j : Fin p.t.width) :=
  slot p.t.size (i.1,j)

omit [NeZero N] in
theorem at_pos (p : Layout L N) (i : p.Blocks) (z : Plot p) (j : Fin p.t.width) :
    (tickAt p i j, land p i z) = p.pos i (j,z) := rfl

omit [NeZero N] in
theorem landed {i : p.Blocks} {x : Site L} :
    x ∈ ground p i ↔ index p.x x.1 = i.2.1 ∧ index p.y x.2 = i.2.2 := by
  constructor
  · intro hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨index_eq ..,index_eq ..⟩
  intro hx
  rcases x with ⟨x,y⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot p.x.size).surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := (slot p.y.size).surjective y
  simp only [index_eq] at hx
  obtain ⟨rfl,rfl⟩ := hx
  exact mem_image.mpr ⟨(b,d),mem_univ _,rfl⟩

end XY.Square.Gale
