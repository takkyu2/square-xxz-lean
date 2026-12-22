module

public import XXZ.SpoolOne

/-!
# Allocating one subinterval per additional record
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

structure Pass (B : ℕ) (h : p.t.width=z*(G*D)) (M : Board L N) (u : Story L N)
    (j : p.Blocks) (w : Fin z) (P : Mark L N → Prop) where
  job : Moor.Job h M u j w P
  word : Helm.Word (Loft.area p j B) job.edge job.moving job.fixed
  len : word.data.length ≤ G

theorem exists_pass (hp : Sleet.Fits p M.n B) (hb : 64 ≤ B) (hl : 10*B ≤ L+3)
    (hg : Loft.limit B ≤ G) (d : Moor.Job h M u j w P) :
    Nonempty (Pass B h M u j w P) := by
  obtain ⟨f,hf⟩ := Loft.ready hp hb hl d
  exact ⟨⟨d,f,hf.trans hg⟩⟩

namespace Pass

variable (d : Pass B h M u j w P)

abbrev Ix := Fin d.word.data.length
def idx (k : d.Ix) : Fin G := ⟨k.val,k.isLt.trans_le d.len⟩
def recAt (k : d.Ix) := d.word.data[k.val]
def time (k : d.Ix) (s : Fin D) :=
  beat h j (Gale.next w) (slot rfl (d.idx k,s))

def entry (k : d.Ix) : Crew.Ticket L N := (d.recAt k,univ.image (d.time k))

def list := univ.image d.entry

theorem listed (k : d.Ix) : d.entry k ∈ d.list := mem_image.mpr ⟨k,mem_univ _,rfl⟩
theorem internal (k : d.Ix) : Helm.inside (Loft.area p j B) (d.recAt k).1 :=
  d.word.good.1 _ (List.getElem_mem _)

end Pass

end XY.Square.Spool
