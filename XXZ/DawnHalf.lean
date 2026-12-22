module

public import XXZ.RegionEstimate

/-!
# Projection from a dyadic refinement of a cyclic partition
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

variable {x y : Facet.Partition N}

def narrow (x y : Facet.Partition N) := y.width = 2*x.width

theorem narrow.count (h : narrow x y) : x.count = y.count*2 := by
  have hz : x.count*x.width = y.count*2*x.width :=
    x.size.symm.trans (y.size.trans (by rw [mul_assoc,← show y.width = _ from h]))
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos _) hz

def narrow.tray (h : narrow x y) : Facet.Partition x.count :=
  ⟨y.count,2,y.even,h.count⟩

def narrow.up (h : narrow x y) (i : Fin x.count) : Fin y.count :=
  index h.tray i

def narrow.down (h : narrow x y) (i : Fin y.count) (j : Fin 2) : Fin x.count :=
  slot h.count (i,j)

theorem narrow.up_down (h : narrow x y) (i : Fin y.count) (j : Fin 2) :
    h.up (h.down i j) = i := index_eq h.tray i j

theorem narrow.comp (h : narrow x y) (i : Fin y.count) (j : Fin 2) (k : Fin x.width) :
    slot x.size (h.down i j,k) = slot y.size (i,slot (show y.width = 2*x.width from h) (j,k)) := by
  apply Fin.ext
  simp only [down,slot_val]
  rw [show y.width = _ from h]
  ring

theorem narrow.up_index (h : narrow x y) (i : Fin N) :
    h.up (index x i) = index y i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot x.size).surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := (slot h.count).surjective a
  rw [index_eq]
  change h.up (h.down c d) = index y (slot x.size (h.down c d,b))
  rw [h.up_down,h.comp,index_eq]

end XY.Square.Dawn
