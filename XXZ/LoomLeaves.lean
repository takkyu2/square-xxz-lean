module

public import XXZ.LoomFloor

/-!
# A triangular table for the visible branches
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

abbrev CutTable := ℕ → ℕ → High → Rows

def triangle (X : CutTable) (i j : ℕ) (r : High) :=
  if i < j then trans 19 64 (X j i r) else X i j r

def leafTest (n : ℕ) (B : ℕ → Branch) (f : Chart) (F : Forks) (X : CutTable) :=
  scan n id fun x y r =>
    Nat.blt x y || cuts 338 64 19 5 174 (p.leaves f F (B x) (B y) r) (X x y r)

variable (h : ∀ i : Site, p.Suitable i)

def ReadLeg (k : ℕ) (u : ℤ) (n : ℕ) (B : ℕ → Branch) (f : Chart) (X : CutTable) :=
  ∀ i j : Fin n, ∀ r, Approx (triangle X i j r)
    (leg (p.bundle h) p.display k f u (B i) (B j) r)

theorem all_leaves {u : ℤ} {T : ℕ → Tail} {f : Chart} {F : Forks} {X : CutTable}
    (pre : ℕ → Small × Fin m)
    (hf : ∀ x y : Fin m, ∀ i, p.Forked h k u f F (T x) (T y) i)
    (he : Piece (p.leafTest n (fun i => ((pre i).1,T (pre i).2)) f F X) 0 (n*n*13)) :
    p.ReadLeg h k u n (fun i => ((pre i).1,T (pre i).2)) f X := by
  let B (i : ℕ) : Branch := ((pre i).1,T (pre i).2)
  have hw (i j : Fin n) (r : High) (hij : ¬ i.val < j.val) :
      Approx (X i j r) (leg (p.bundle h) p.display k f u (B i) (B j) r) := by
    have ht := scan_ok he i j r
    simp only [id_eq,Bool.or_eq_true,Nat.blt_eq,hij,false_or] at ht
    exact p.leaf_checked h (x:=B i) (y:=B j) (hf (pre i).2 (pre j).2) ht
  intro i j r
  rw [triangle]
  split
  · next hl =>
      have hm := (hw j i r (by omega)).turn
      rw [leg_star] at hm
      exact hm
  · next hl => exact hw i j r hl

end Board

end XY.Square.Weld.Loom
