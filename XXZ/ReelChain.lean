module

public import XXZ.ReelRead

/-!
# Color histories between fixed endpoints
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

def rule (Q : Config (Site L) → Prop) (a : Letter L) (σ τ : Config (Site L)) :=
  Paired (Region.plain a) σ τ ∧ ∀ e, a=some (e,false) → Q σ

def track (Q : Config (Site L) → Prop) (f : ℕ → Letter L) (n : ℕ)
    (c : ℕ → Config (Site L)) :=
  ∀ i, i < n → rule Q (f i) (c i) (c (i+1))

def chain (Q : Config (Site L) → Prop) (f : ℕ → Letter L) (n : ℕ)
    (σ τ : Config (Site L)) :=
  ∃ c, c 0=σ ∧ c n=τ ∧ track Q f n c

theorem more :
    chain Q f (n+1) σ τ ↔ ∃ η, rule Q (f 0) σ η ∧ chain Q (f ∘ Nat.succ) n η τ := by
  constructor
  · rintro ⟨c,rfl,rfl,hc⟩
    exact ⟨_,hc 0 (by omega),c ∘ Nat.succ,rfl,rfl,fun i hi => hc (i+1) (by omega)⟩
  rintro ⟨η,hη,c,rfl,rfl,hc⟩
  let v : ℕ → Config (Site L) := fun i => Nat.casesOn i σ c
  refine ⟨v,rfl,rfl,?_⟩
  rintro (_|i) hi
  · exact hη
  exact hc i (by omega)

end XY.Square.Reel
