module

public import XXZ.FilmPass

/-!
# Adjoining a pair of auxiliary bits to every virtual plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


def block4 (F : Bool → Bool → Rows) (i : ℕ) :=
  [(F false false)[i]?.getD 0,(F false true)[i]?.getD 0,
   (F true false)[i]?.getD 0,(F true true)[i]?.getD 0]

def combine (r n g : ℕ) (F : Bool → Bool → Rows) :=
  (List.range r).map fun i => Strip.Lanes.transpose 96 (r*n) g 2 (block4 F i)

theorem combine_length (r n g : ℕ) (F : Bool → Bool → Rows) :
    (combine r n g F).length = r := by simp [combine]

theorem combined (F : Bool → Bool → Rows) (hg : r*4^n ≤ 2^g) (s : Bool)
    (x y : Row (n+1)) :
    environment r (4^(n+1)) (combine r (4^n) g F) (serial s x y) =
      environment r (4^n) (F (pieces s n x).2 (pieces s n y).2)
        (serial s (pieces s n x).1 (pieces s n y).1) := by
  rw [serial_succ,environment,environment]
  congr 2
  ext i j
  let a := serial s (pieces s n x).1 (pieces s n y).1
  let u := (pieces s n x).2
  let v := (pieces s n y).2
  have ht : (twin u v).val < (block4 F i).length := (twin u v).isLt
  have hh := transpose_digit (by decide : 0 < 96) hg
    (by simp [block4] : (block4 F i).length ≤ 2^2) ht (address j a).isLt
  have hw (b c : Bool) (h : (twin b c).val < (block4 F i).length) :
      (block4 F i)[(twin b c).val]'h =
      (F b c)[i.val]?.getD 0 := by
    cases b <;> cases c <;> rfl
  rw [hw u v ht] at hh
  have hi : i.val < (List.range r).length := by simp
  have hd : j.val * 4^(n+1) + (a.val*4+(twin u v).val) =
      (address j a).val * (block4 F i).length + (twin u v).val := by
    change _ = (j.val*4^n+a.val)*4+_
    ring
  simp only [plane,Matrix.of_apply,Strip.Lanes.val,combine,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some,List.getElem_range,Strip.Lanes.scalar,Fin.val_cast]
  change (Gram.digit 96 _ (j.val * 4^(n+1) + (a.val*4+(twin u v).val)) : ℤ) - _ = _
  rw [hd,hh]
  rfl

def quartet (r n g : ℕ) (p : Rows) (xs ys : Bool → Slices) :=
  combine r (4^n) g fun x y => promote r (4^n) g p (xs x) (ys y)

def approved (r n g : ℕ) (p : Rows) (xs ys : Bool → Slices) : Bool :=
  [false,true].all fun x => [false,true].all fun y =>
    inspect r (4^n) g p (xs x) (ys y)

theorem approved.check {xs ys : Bool → Slices}
    (h : approved r n g p xs ys = true) (x y : Bool) :
    inspect r (4^n) g p (xs x) (ys y) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h x (by cases x <;> simp)) y (by cases y <;> simp)

end SquareBand.Film
