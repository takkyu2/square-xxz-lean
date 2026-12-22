module

public import XXZ.LoomOverlap

/-!
# The two lists of column labels for a hop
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

structure Line where
  fromCol : ℕ → Site
  toCol : ℕ → Site
  normal : ℕ → Rows
  signed : ℕ → Rows

def distinct (n : ℕ) (f : ℕ → Site) :=
  Test.each n fun i => Test.each n fun j => i == j || (f i).val != (f j).val

theorem distinct_ok {f : ℕ → Site} (h : distinct n f) :
    Function.Injective (fun i : Fin n => f i) := by
  intro i j he
  have hh := Test.each_iff.mp (Test.each_iff.mp h i) j
  simp [he] at hh
  exact Fin.ext hh

variable (l : Line)

def checkLine (n : ℕ) := distinct n l.fromCol && distinct n l.toCol &&
  Test.each n fun i =>
    p.checkArm (l.toCol i) (l.fromCol i) (l.normal i) (l.signed i)

theorem check_ok {n : ℕ} (hl : p.checkLine l n) :
    Function.Injective (fun i : Fin n => l.fromCol i) ∧
    Function.Injective (fun i : Fin n => l.toCol i) ∧
    ∀ i : Fin n, p.checkArm (l.toCol i) (l.fromCol i) (l.normal i) (l.signed i) := by
  rw [checkLine,Bool.and_eq_true,Bool.and_eq_true] at hl
  exact ⟨distinct_ok hl.1.1,distinct_ok hl.1.2,Test.each_iff.mp hl.2⟩

def isV (n k : ℕ) := Test.each n fun i => Test.each 9 fun a =>
  p.display (l.toCol i) a == p.display (l.fromCol i) a +
    ((if a = k then -1 else 0) + (if a = k+1 then 1 else 0))

def isH (n k : ℕ) := Test.each n fun i => Test.each 9 fun a =>
  p.display (l.toCol i) a == p.display (l.fromCol i) a + (if a = k then -1 else 0)

theorem isV_ok (hk : k < 8) (hv : p.isV l n k) (i : Fin n) :
    VShift p.display k (l.fromCol i) (l.toCol i) := by
  intro j
  by_cases hj : j < 9
  · exact eq_of_beq (Test.each_iff.mp (Test.each_iff.mp hv i) ⟨j,hj⟩)
  simp [p.display_short _ j (by omega),show j ≠ k by omega,show j ≠ k+1 by omega]

theorem isH_ok (hk : k < 9) (hv : p.isH l n k) (i : Fin n) :
    HShift p.display k (l.fromCol i) (l.toCol i) := by
  intro j
  by_cases hj : j < 9
  · exact eq_of_beq (Test.each_iff.mp (Test.each_iff.mp hv i) ⟨j,hj⟩)
  simp [p.display_short _ j (by omega),show j ≠ k by omega]

end Board

end XY.Square.Weld.Loom
