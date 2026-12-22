module

public import XXZ.ReelRange

/-!
# Projection to the records meeting the operating square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {w : List (Record L)} {X : Finset (Site L)}
  {f : ℕ → Option (Record L)} {e : Edge L}
  {σ τ η : Config (Site L)} {Q : Config (Site L) → Prop}
  {α : Fin w.length → ℕ}

variable {a : Letter L} {x : Site L}

def meets (X : Finset (Site L)) (e : Edge L) := ∃ x ∈ X, Walls.incident e x

def closed (X : Finset (Site L)) (a : Letter L) :=
  ∀ m, a=some m → meets X m.1 → Helm.inside X m.1

def cut (X : Finset (Site L)) (a : Letter L) :=
  a.bind fun m => if meets X m.1 then some m else none

def part (X : Finset (Site L)) (u : Story L N) (c : ℕ → Fin N) (r : ℕ) := cut X (u (c r))

def clip (X : Finset (Site L)) (σ : Config (Site L)) : Config (Site L) :=
  fun x => if x ∈ X then σ x else false

theorem meet (h : Helm.inside X e) : meets X e := ⟨_,h.1,.inl rfl⟩

theorem clipped (hx : x ∈ X) : clip X σ x = σ x := ite_eq_left hx

theorem cuts : cut X a = some m ↔ a = some m ∧ meets X m.1 := by
  cases a with
  | none => simp [cut]
  | some b =>
    by_cases he : b=m
    · subst b;by_cases hb : meets X m.1 <;> simp [cut,hb]
    by_cases hb : meets X b.1 <;> simp [cut,hb,he]

theorem closed_of (h : ∀ m, cut X a = some m → Helm.inside X m.1) : closed X a :=
  fun m ha hm => h m (cuts.mpr ⟨ha,hm⟩)

end XY.Square.Reel
