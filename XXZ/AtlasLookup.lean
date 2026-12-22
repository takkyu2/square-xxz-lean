module

public import XXZ.AtlasFast

/-!
# Exact coordinate reduction for a family of projected matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

structure Book where
  locations : Checked motion
  patterns : Checked transfer
  rules : Rules
  extra : ℕ → List ℕ

structure Script where
  calls : Index
  words : Index

def token (B : Book) (D : Index) (k i j l : ℕ) (c : ℤ) :=
  let x := B.locations.data i
  let e := B.patterns.data j
  testR (Nat.ble (Nat.succ i) B.locations.size && Nat.ble (Nat.succ j) B.patterns.size &&
    pairTest x e && Nat.beq (lhs x e) k && Nat.beq (rhs x e) (D l)) (monomial l c)

theorem token_ok (B D k i j l c) :
    Comes D (token B D k i j l c) (fun w => (c:ℝ)*moment w (unpack k)) := by
  apply Comes.test
  intro h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  filter_upwards [oriented (B.locations.get h.1.1.1.1) (B.patterns.get h.1.1.1.2)
    h.1.1.2] with w hw
  rw [← h.1.2,hw,h.2]
  exact means_mono l c

def consult (B : Book) (D : Index) (k z : ℕ) (c : ℤ) :=
  token B D k (Nat.land z 262143) (Nat.land (Nat.shiftRight z 18) 32767)
    (Nat.shiftRight z 33) c

def reduce (B : Book) (D : Index) (p : ℕ) (H : Index) : Lin (Pairs ℕ) → ℕ → Report
  | [], _ => blank
  | a::u, i => sumR (consult B D (matchKey p a.1) (H i) a.2)
      (reduce B D p H u (Nat.succ i))

theorem reduce_ok (B D p H) (l : Lin (Pairs ℕ)) (i) (h : l.all fun x => small n x.1) :
    Comes D (reduce B D p H l i)
      (fun w => val (fun u => moment w (carry (picture p n) u)) l) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he := token_ok B D (matchKey p a.1) (Nat.land (H i) 262143)
      (Nat.land (Nat.shiftRight (H i) 18) 32767) (Nat.shiftRight (H i) 33) a.2
    rw [match_eq _ h.1] at he
    exact he.add (ih _ h.2)

def interpret (B : Book) (D : Index) (H : Index) (r : Proof) (p X Y i : ℕ) :=
  testR (Nat.beq (tileKey p r.T.left) X && Nat.beq (tileKey p r.T.right) Y &&
    imageOk p r.n 0) (reduce B D p H r.T.rhs i)

theorem interpret_ok (B D H r p X Y i) :
    Comes D (interpret B D H r p X Y i) (fun w => full w (tile X) (tile Y)) := by
  apply Comes.test
  intro hh
  have hs := r.bound
  simp only [Template.sized,Bool.and_eq_true] at hs
  simp only [Bool.and_eq_true,Nat.beq_eq] at hh
  filter_upwards [fast_ok r.valid (picture_inj hh.2),
    reduce_ok B D p H _ i hs.2] with w hw h'
  rw [← hh.1.1,← hh.1.2,tile_eq _ hs.1.1,tile_eq _ hs.1.2,hw]
  exact h'

def assign (X Y : ℕ) (e : List ℕ) :=
  Nat.add (Nat.shiftRight X 7) (Nat.shiftLeft (gather (Nat.shiftRight Y 7) e)
    (Nat.mul 10 (Nat.land (Nat.shiftRight X 3) 15)))

def query (B : Book) (D : Index) (s : Script) (X Y i : ℕ) :=
  let v := s.calls i
  let j := Nat.land v 4095
  interpret B D s.words (B.rules j) (assign X Y (B.extra j)) X Y (Nat.shiftRight v 12)

theorem query_ok (B D s X Y i) :
    Comes D (query B D s X Y i) (fun w => full w (tile X) (tile Y)) := interpret_ok ..

end XY.Square.Dots.Atlas
