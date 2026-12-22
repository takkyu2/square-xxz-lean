module

public import XXZ.LoftSafe

/-!
# Reaching a common corner
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Loft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Helm

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

variable {o : Site L} {i j k l m : ℕ}
open scoped Fin.CommRing

theorem via (hn : n < L+3) (hx : x ∈ inner o n) (hy : y ∈ inner o n)
    (ha : a ∈ rim o n x y) :
    Helm.Walk (rim o n x y) (pt o 0 0) a (n+n+n) := by
  obtain ⟨i,j,_,hi,_,hj,rfl⟩ := from_grid (mem_filter.mp ha).1
  rcases ray hn hi hj ha with hr|hr|hr
  · exact (around hn hx hy (Nat.zero_le _) hj (.inl rfl)).join (row (Nat.zero_le _) hi hr)
  · exact (around hn hx hy le_rfl hj (.inr (.inl rfl))).join (row hi le_rfl hr).rev
  exact (around hn hx hy hi (Nat.zero_le _) (.inr (.inr rfl))).join (col (Nat.zero_le _) hj hr)

theorem inner_way (ha : a ∈ inner o n) : Helm.Walk (inner o n) (pt o 1 1) a (n+n) := by
  obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := from_grid ha
  have h₁ : Helm.Walk (inner o n) (pt o 1 1) (pt o i 1) n :=
    row hi (by omega) (fun l hl h => pt_mem _ hl (h.trans hi') le_rfl (by omega))
  exact h₁.join (col hj (by omega) (fun l hl h => pt_mem _ hi hi' hl (h.trans hj')))

end XY.Square.Loft
