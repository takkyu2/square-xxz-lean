module

public import XXZ.SpoolPass

/-!
# Each subinterval has D distinct permitted times
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Pass

variable (d : Pass B h M u j w P)

theorem time_eq {l l' : d.Ix} {s s' : Fin D} (ht : d.time l s = d.time l' s') :
    l=l' ∧ s=s' := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((slot (show G*D=G*D from rfl)).injective (beat_eq ht).2)
  exact ⟨Fin.ext (congrArg (@Fin.val G) h₁),h₂⟩

theorem no_overlap {l l' : d.Ix} (h₁ : i ∈ (d.entry l).2) (h₂ : i ∈ (d.entry l').2) :
    l=l' := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨s',_,hs'⟩ := mem_image.mp h₂
  exact (d.time_eq hs'.symm).1

theorem clean : Crew.apart d.list := by
  intro a ha b hb i hi hi' _
  obtain ⟨l,_,rfl⟩ := mem_image.mp ha
  obtain ⟨l',_,rfl⟩ := mem_image.mp hb
  exact congrArg d.entry (d.no_overlap hi hi')

theorem card (l : d.Ix) : (d.entry l).2.card = D := by
  have hi : Function.Injective (d.time l) := fun _ _ he => (d.time_eq he).2
  exact (card_image_of_injective _ hi).trans ((card_univ).trans (Fintype.card_fin D))

end Pass

end XY.Square.Spool
