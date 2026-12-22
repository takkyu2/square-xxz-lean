module

public import XXZ.LoomStencil

/-!
# Error of the integer crossing for two arbitrary selected patterns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open Contraction
open SquareBand.Gram


variable (h : ∀ i : Site, p.Suitable i)
variable {L R : StripLabels} {f : Chart} {X Y : PackTable} {l r : Wing ℤ}

def assigned (L R : StripLabels) (n : ℕ) (i : Fin n) := L.visible R i

def contact (k : ℕ) (f : Chart) (l r : Wing ℤ) (L R : StripLabels) (n : ℕ) :=
  (p.large h).localSum
    (windowV (b:=p.display) (k:=k) (l:=l) (r:=r) f (assigned L R n))

theorem contact_pos (g : (p.bundle h).Ready) :
    (p.contact h k f l r L R n).PosSemidef :=
  local_nonneg _ ((p.bundle h).extendReady g) _ (window_keeps f (assigned L R n))

theorem contact_val (i j : Fin n) :
    p.contact h k f l r L R n i j =
      paired (p.bundle h) p.display k f l.1 r.1 (L.visible R i) (L.visible R j) :=
  window_entry _ _ _ _ (assigned L R n) _ _ i j

theorem left_label (L R : StripLabels) (i : ℕ) :
    atLeft (L.visible R i) = L.label i := rfl

theorem right_label (L R : StripLabels) (i : ℕ) (he : L.same R i) :
    atRight (L.visible R i) = R.label i := Prod.ext (eq_of_beq he) rfl

theorem read_leg {u : ℤ} (hi : L.fits n a)
    (hx : p.ReadLeg h k u a L.path f (rows X)) (i j : Fin n) :
    ∀ s, Approx (unpacked (view X (L.lookup i) (L.lookup j)) s)
      (leg (p.bundle h) p.display k f u (L.label i) (L.label j) s) := by
  have hl (i : Fin n) : L.lookup i < a := Nat.blt_eq.mp (Test.each_iff.mp hi i)
  rw [view_eq]
  exact hx ⟨_,hl i⟩ ⟨_,hl j⟩

theorem raw_error (hi : L.fits n a) (hj : R.fits n b) (hl : Test.each n (L.same R))
    (hx : p.ReadLeg h k l.1 a L.path f (rows X)) (hy : p.ReadLeg h k r.1 b R.path f (rows Y))
    (i j : Fin n) :
    |p.contact h k f l r L R n i j - (rawCross X Y L R i j : ℝ) / 2^138| ≤ 3/10^19 := by
  rw [p.contact_val h,rawCross,contribution_eq]
  refine p.grid_error h ?_ ?_
  · rw [left_label,left_label]; exact p.read_leg h hi hx i j
  rw [right_label _ _ _ (Test.each_iff.mp hl i),right_label _ _ _ (Test.each_iff.mp hl j)]
  exact p.read_leg h hj hy i j

end Board

end XY.Square.Weld.Loom
