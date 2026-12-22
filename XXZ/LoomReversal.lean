module

public import XXZ.LoomMotions

/-!
# The same price certificate applies after exchanging the two wings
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

open XY.Square.Weld.Frame

variable {L R : StripLabels} {l r : Wing ℤ} {f : Chart} {P : Words} {u : Tape ℤ}


def indexPair (x : Tail) := 8*x.1.val + x.2.val

def slot (W : Words) (x : Visible) :=
  SquareBand.Gram.digit 11 (W x.1) (64 * indexPair x.2.1 + indexPair x.2.2)

def unique (W : Words) (n : ℕ) (L R : StripLabels) :=
  Test.each n fun i => slot W (L.visible R i) == i

theorem unique_ok {W : Words} (h : unique W n L R) :
    Function.Injective (assigned L R n) := by
  intro i j he
  have hi : slot W (assigned L R n i) = i := eq_of_beq (Test.each_iff.mp h i)
  have hj : slot W (assigned L R n j) = j := eq_of_beq (Test.each_iff.mp h j)
  exact Fin.ext (by rw [← hi,← hj,he])

theorem same_reverse (h : Test.each n (L.same R)) : Test.each n (R.same L) := by
  apply Test.each_iff.mpr
  intro i
  have he : (L.label i).1 = (R.label i).1 := eq_of_beq (Test.each_iff.mp h i)
  simp [StripLabels.same,he]

theorem inj_reverse (h : Test.each n (L.same R)) (hi : Function.Injective (assigned L R n)) :
    Function.Injective (assigned R L n) := by
  have he (i : Fin n) : assigned L R n i =
      ((assigned R L n i).1,(assigned R L n i).2.2,(assigned R L n i).2.1) :=
    Prod.ext (eq_of_beq (Test.each_iff.mp h i)) rfl
  intro i j hij
  exact hi (by rw [he i,he j,hij])

theorem mass_flip (q : Bundle Site V) (b : Site → ℕ → ℤ) (k : ℕ) (l r : Wing ℤ) (x : ℤ) :
    massV q b k l r x = massV q b k r l x := by
  unfold massV clasp
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc _ _ q.S,trace_mul_comm,← Matrix.mul_assoc]

variable (h : ∀ i : Site, p.Suitable i)

theorem contact_flip (hs : Test.each n (L.same R)) :
    p.contact h k f l r L R n = p.contact h k f r l R L n := by
  ext i j
  rw [p.contact_val h,p.contact_val h,paired_inner,paired_inner]
  simp only [left_label,right_label _ _ _ (Test.each_iff.mp hs i),
    right_label _ _ _ (Test.each_iff.mp hs j),
    right_label _ _ _ (Test.each_iff.mp (same_reverse hs) i),
    right_label _ _ _ (Test.each_iff.mp (same_reverse hs) j),p.dressed h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

end Board

end XY.Square.Weld.Loom
