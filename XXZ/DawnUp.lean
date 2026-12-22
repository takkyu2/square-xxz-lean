module

public import XXZ.DawnStep

/-!
# A dyadic hierarchy of space and time cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

structure Split (p q : Layout L N) : Prop where
  t : narrow p.t q.t
  x : narrow p.x q.x
  y : narrow p.y q.y

abbrev Bit := Facet.Grid 2 2 2

namespace Split

def up (h : Split p q) (i : p.Blocks) : q.Blocks :=
  (h.t.up i.1,h.x.up i.2.1,h.y.up i.2.2)

def down (h : Split p q) (i : q.Blocks) (j : Bit) : p.Blocks :=
  (h.t.down i.1 j.1,h.x.down i.2.1 j.2.1,h.y.down i.2.2 j.2.2)

theorem up_down (h : Split p q) (i : q.Blocks) (j : Bit) :
    h.up (h.down i j) = i :=
  Prod.ext (h.t.up_down ..) (Prod.ext (h.x.up_down ..) (h.y.up_down ..))

theorem all_down (h : Split p q) (i : p.Blocks) : ∃ b : Bit, h.down (h.up i) b = i := by
  let a := (slot h.t.count).symm i.1
  let b := (slot h.x.count).symm i.2.1
  let c := (slot h.y.count).symm i.2.2
  refine ⟨(a.2,b.2,c.2),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact (slot h.t.count).apply_symm_apply _
  · exact (slot h.x.count).apply_symm_apply _
  exact (slot h.y.count).apply_symm_apply _

theorem up_loc (h : Split p q) (x : Mark L N) :
    h.up (loc p x) = loc q x :=
  Prod.ext (h.t.up_index _) (Prod.ext (h.x.up_index _) (h.y.up_index _))

theorem near_up (h : Split p q) {i j : p.Blocks} (a : Close p i j) :
    Close q (h.up i) (h.up j) :=
  ⟨h.t.one a.1,h.x.one a.2.1,h.y.one a.2.2⟩

theorem join (h : Split p q) {i j k : p.Blocks} (a : Close p i j) (b : Close p j k) :
    Close q (h.up i) (h.up k) :=
  ⟨h.t.join a.1 b.1,h.x.join a.2.1 b.2.1,h.y.join a.2.2 b.2.2⟩

end Split

end XY.Square.Dawn
