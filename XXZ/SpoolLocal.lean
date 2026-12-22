module

public import XXZ.SpoolDisjoint

/-!
# The family satisfies all local cost and uniqueness tests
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

theorem covers (hp : Sleet.Fits p n B) (hb : 64 ≤ B)
    (ha : a ∈ d.list) (hi : i ∈ a.2) : gate h j w i a.1 := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp hi
  have hw : d.time l s ∈ run h j (Gale.next w) := beat_mem ..
  exact ⟨hw,Loft.near_cell hp hb M.r.parity (d.internal l).1 (.inl rfl)
    (run_inside _ _ _ _ hw)⟩

theorem one : ∃! a, a ∈ d.list ∧ a.1.2=false := by
  obtain ⟨l,hl,hu⟩ := solo d.word.good.2.2
  refine ⟨d.entry l,⟨d.listed l,hl⟩,?_⟩
  rintro a ⟨ha,he⟩
  obtain ⟨l',_,rfl⟩ := mem_image.mp ha
  exact congrArg d.entry (hu l' he)

theorem done (hp : Sleet.Fits p n B) (hb : 64 ≤ B) : Cord.Local h j w G D d.list := by
  refine ⟨d.clean,fun _ ha _ hi => d.covers hp hb ha hi,?_,?_,d.one⟩
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact d.len)
  intro a ha
  obtain ⟨l,_,rfl⟩ := mem_image.mp ha
  exact d.card l

end Pass

end XY.Square.Spool
