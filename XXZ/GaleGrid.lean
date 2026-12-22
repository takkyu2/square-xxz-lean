module

public import XXZ.GaleUnite

/-!
# Outgoing bonds cover the interior of the spatial grid
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

abbrev Directions (p : Layout L N) := Plot p × Bool

def label (p : Layout L N) (j : p.Blocks) (a : Directions p) : Record L :=
  ((land p j a.1,a.2),false)

omit [NeZero N] in
theorem label_start (p : Layout L N) (j : p.Blocks) (a : Directions p) :
    (label p j a).1.1 ∈ ground p j :=
  mem_image.mpr ⟨_,mem_univ a.1,rfl⟩

omit [NeZero N] in
theorem label_card (hp : Sleet.Fits p n B) :
    Fintype.card (Directions p) = B^2*2 := by
  simp [Directions,Plot,hp.x,hp.y,pow_two]

theorem hop (x : Facet.Partition N) {a b : Fin x.width} (i : Fin x.count)
    (h : b.val=a.val+1) :
    slot x.size (i,b) = slot x.size (i,a) + 1 := by
  rw [← slot_step x i a (show a.val+1 < x.width by omega)]
  exact congrArg (slot x.size) (Prod.ext rfl (Fin.ext h))

omit [NeZero N] in
theorem right (j : p.Blocks) {a b : Fin p.x.width} (y : Fin p.y.width)
    (h : b.val=a.val+1) :
    land p j (b,y) = tip (label p j ((a,y),false)).1 := by
  simp [land,tip,label,project,step,Prod.ext_iff]
  exact ⟨hop p.x j.2.1 h,(add_zero _).symm⟩

omit [NeZero N] in
theorem above (j : p.Blocks) (x : Fin p.x.width) {a b : Fin p.y.width}
    (h : b.val=a.val+1) :
    land p j (x,b) = tip (label p j ((x,a),true)).1 := by
  simp [land,tip,label,project,step,Prod.ext_iff]
  exact ⟨(add_zero _).symm,hop p.y j.2.2 h⟩

end XY.Square.Gale
