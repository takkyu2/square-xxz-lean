module

public import XXZ.HelmBridge

/-!
# A local word specification with exactly one marked observation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Helm

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

def observe (x y : Site L) (Q : Bool → Bool → Prop) (σ : Config (Site L)) := Q (σ x) (σ y)

def fulfills (e : Edge L) (x y r s : Site L) (w : List (Record L)) :=
  ∀ (Q : Bool → Bool → Prop) (σ τ : Config (Site L)),
    drive (observe r s Q) ((e,true)::w) σ τ ↔ bend e σ τ ∧ Q (σ x) (σ y)

def inside (X : Finset (Site L)) (e : Edge L) := e.1 ∈ X ∧ tip e ∈ X

def valid (X : Finset (Site L)) (r s : Site L) (w : List (Record L)) :=
  (∀ m ∈ w, inside X m.1) ∧
    (∀ f, (f,false) ∈ w → ends f r s) ∧ (w.filter (fun m => !m.2)).length = 1

structure Word (X : Finset (Site L)) (e : Edge L) (x y : Site L) where
  r : Site L
  s : Site L
  data : List (Record L)
  good : valid X r s data
  fits : fulfills e x y r s data

def can (X : Finset (Site L)) (e : Edge L) (x y : Site L) (n : ℕ) :=
  ∃ w : Word X e x y, w.data.length ≤ n

theorem can.mono {n k : ℕ} (h : can X e x y n) (he : n ≤ k) : can X e x y k := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.trans he⟩

end XY.Square.Helm
