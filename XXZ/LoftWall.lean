module

public import XXZ.LoftLine

/-!
# Paths along the intact boundary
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

def inner (o : Site L) (n : ℕ) := grid o 1 (n-1)
def rim (o : Site L) (n : ℕ) (x y : Site L) := without (grid o 0 n) x y

theorem wall (hn : n < L+3) (hx : x ∈ inner o n)
    (hi : i ≤ n) (hj : j ≤ n) (he : i=0 ∨ i=n ∨ j=0 ∨ j=n) :
    x ≠ pt o i j := by
  obtain ⟨k,l,hk,hk',hl,hl',rfl⟩ := from_grid hx
  intro h
  obtain ⟨rfl,rfl⟩ := inj hn (by omega) (by omega) hi hj h
  omega

theorem on_edge (hn : n < L+3) (hx : x ∈ inner o n) (hy : y ∈ inner o n)
    (hi : i ≤ n) (hj : j ≤ n) (he : i=0 ∨ i=n ∨ j=0 ∨ j=n) :
    pt o i j ∈ rim o n x y :=
  mem_filter.mpr ⟨pt_mem _ (Nat.zero_le _) hi (Nat.zero_le _) hj,
    wall hn hx hi hj he,wall hn hy hi hj he⟩

theorem around (hn : n < L+3) (hx : x ∈ inner o n) (hy : y ∈ inner o n)
    (hi : i ≤ n) (hj : j ≤ n) (he : i=0 ∨ i=n ∨ j=0) :
    Helm.Walk (rim o n x y) (pt o 0 0) (pt o i j) (n+n) := by
  have h₁ : Helm.Walk (rim o n x y) (pt o 0 0) (pt o i 0) n :=
    row (Nat.zero_le _) hi (fun l _ h => on_edge hn hx hy (h.trans hi) (Nat.zero_le _) (by simp))
  have h₂ : Helm.Walk (rim o n x y) (pt o i 0) (pt o i j) n :=
    col (Nat.zero_le _) hj (fun l _ h => on_edge hn hx hy hi (h.trans hj) (by omega))
  exact h₁.join h₂

end XY.Square.Loft
