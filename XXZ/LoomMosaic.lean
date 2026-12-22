module

public import XXZ.LoomContact

/-!
# Breaking the crossing into rectangles with a common center pair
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


structure BlockPlan where
  start : ℕ
  p : ℕ
  q : ℕ
  x : ℕ
  y : ℕ

def BlockPlan.pos (B : BlockPlan) (i j : ℕ) := B.start + i * B.q + j

structure Location where
  code : ℕ
  a : ℕ
  b : ℕ

structure Plan where
  cell : ℕ → BlockPlan
  loc : ℕ → Location

def Plan.good (P : Plan) (L R : StripLabels) (i : ℕ) :=
  let d := P.loc i
  let C := P.cell d.code
  Nat.blt d.code 8 && Nat.blt d.a C.p && Nat.blt d.b C.q &&
    C.pos d.a d.b == i && C.x + d.a == L.lookup i && C.y + d.b == R.lookup i

structure Recorded (P : Plan) (L R : StripLabels) (i : ℕ) : Prop where
  code : (P.loc i).code < 8
  a : (P.loc i).a < (P.cell (P.loc i).code).p
  b : (P.loc i).b < (P.cell (P.loc i).code).q
  pos : (P.cell (P.loc i).code).pos (P.loc i).a (P.loc i).b = i
  x : (P.cell (P.loc i).code).x + (P.loc i).a = L.lookup i
  y : (P.cell (P.loc i).code).y + (P.loc i).b = R.lookup i

theorem recorded {P : Plan} {L R : StripLabels} (h : Test.each n (P.good L R)) (i : Fin n) :
    Recorded P L R i := by
  have ht := Test.each_iff.mp h i
  simp only [Plan.good,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at ht
  exact ⟨ht.1.1.1.1.1,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2,ht.2⟩

def planeTest (X Y : PackTable) (H : Words) (A B : BlockPlan) (z w : ℕ) :=
  let x := z / B.p
  let v := z % B.p
  let y := w / B.q
  let u := w % B.q
  let G := contribution (view X (A.x+x) (B.x+v)) (view Y (A.y+y) (B.y+u))
  G / 2^69 == level H (A.pos x y) (B.pos v u)

def Area (g : ℕ → ℕ → Bool) (x y a b : ℕ) :=
  ∀ i, x ≤ i → i < y → Piece (g i) a b

theorem Area.part {g : ℕ → ℕ → Bool} {x y a b : ℕ}
    (he : Test.each (y-x) fun i => Test.each (b-a) fun j => g (x+i) (a+j)) :
    Area g x y a b := by
  intro i hi hu; apply Piece.part
  exact Piece.part (f:=fun z => Test.each (b-a) fun j => g z (a+j)) he i hi hu

theorem Area.rows {g : ℕ → ℕ → Bool} {x y z a b : ℕ}
    (hl : Area g x y a b) (hr : Area g y z a b) : Area g x z a b := by
  intro i hi hu
  rcases lt_or_ge i y with h|h
  · exact hl i hi h
  exact hr i h hu

theorem Area.cols {g : ℕ → ℕ → Bool} {x y a b c : ℕ}
    (hl : Area g x y a b) (hr : Area g x y b c) : Area g x y a c :=
  fun i hi hu => (hl i hi hu).glue (hr i hi hu)

def Panel (X Y : PackTable) (H : Words) (A B : BlockPlan) :=
  Area (planeTest X Y H A B) 0 (A.p*B.p) 0 (A.q*B.q)

theorem div_mod (x : ℕ) {y : ℕ} (hy : y < n) :
    (x*n+y)/n = x ∧ (x*n+y)%n = y := by
  rw [Nat.mul_comm x,Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt hy,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hy]
  exact ⟨rfl,rfl⟩

theorem pos_lt {x y : ℕ} (hx : x < a) (hy : y < b) : x*b+y < a*b := by
  exact lt_of_lt_of_le (b:=(x+1)*b) (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ hx)

end Board

end XY.Square.Weld.Loom
