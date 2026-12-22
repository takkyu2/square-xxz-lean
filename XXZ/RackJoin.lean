module

public import XXZ.RackRead

/-!
# Unique time and sites of the new joining test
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

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

namespace Pass

variable (d : Pass B h M u j w P)

theorem same_join {l l' : d.Ix} (h₁ : (d.recAt l).2=false)
    (h₂ : (d.recAt l').2=false) : l=l' :=
  (solo d.word.good.2.2).unique h₁ h₂

theorem ends_of {l : d.Ix} (he : (e,false)=d.recAt l) :
    Helm.ends e d.word.r d.word.s :=
  d.word.good.2.1 _ (he.symm ▸ (show d.recAt l ∈ d.word.data from List.getElem_mem _))

end Pass

namespace Batch
variable (pack : Batch B h M u A w P F) (hf : Fill u (A.biUnion F) v)
  {r l : ℕ} {e' : Edge L}

include pack hf

theorem unique_join (hj : j ∈ A) (hr : r < 2*(G*D)) (hl : l < 2*(G*D))
    (ha : part (Loft.area p j B) v (Reel.clock h j w) r = some (e,false))
    (hb : part (Loft.area p j B) v (Reel.clock h j w) l = some (e',false)) : r=l := by
  obtain ⟨i,hi,he⟩ := pack.joining hf hj hr ha
  obtain ⟨k,hk,he'⟩ := pack.joining hf hj hl hb
  obtain rfl := (pack.pass j hj).same_join (congrArg Prod.snd he.symm) (congrArg Prod.snd he'.symm)
  refine clock_inj (pack.room hj) hr hl ((hf.once _ (pack.mem hj i)).unique ⟨hi,?_⟩ ⟨hk,?_⟩)
  · exact (cuts.mp ha).1.trans (congrArg some he)
  exact (cuts.mp hb).1.trans (congrArg some he')

end Batch

end XY.Square.Spool
