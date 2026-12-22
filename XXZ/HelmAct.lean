module

public import XXZ.CordFinish

/-!
# Local words of turns with an observation on each joining bond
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

def bend (e : Edge L) (σ τ : Config (Site L)) := Paired (some (e,true)) σ τ

def drive (Q : Config (Site L) → Prop) :
    List (Record L) → Config (Site L) → Config (Site L) → Prop
  | [],σ,τ => σ=τ
  | (e,true)::w,σ,τ => ∃ η, bend e σ η ∧ drive Q w η τ
  | (_,false)::w,σ,τ => Q σ ∧ drive Q w σ τ

theorem product (Q : Config (Site L) → Prop) (w w' : List (Record L))
    (σ τ : Config (Site L)) :
    drive Q (w++w') σ τ ↔ ∃ η, drive Q w σ η ∧ drive Q w' η τ := by
  induction w generalizing σ with
  | nil => simp [drive]
  | cons m w ih =>
    rcases m with ⟨e,_|_⟩ <;> simp only [List.cons_append,drive,ih]
    · simp only [and_assoc,exists_and_left]
    constructor
    · rintro ⟨η,h,ξ,hg,hk⟩
      exact ⟨ξ,⟨η,h,hg⟩,hk⟩
    rintro ⟨ξ,⟨η,h,hg⟩,hk⟩
    exact ⟨η,h,ξ,hg,hk⟩

theorem finish :
    drive Q (w++[(e,true)]) σ τ ↔ ∃ η, drive Q w σ η ∧ bend e η τ := by
  simp [product,drive]

end XY.Square.Helm
