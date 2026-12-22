module

public import XXZ.Sheet.Strip.Weighted

/-!
# Checking the Euclidean division of boundary entries

The sign of a numerator changes for a skew-symmetric matrix. The
denominator contains the exact factor four because the two triangular
parts encode twice the numerator of each original entry.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset Matrix

def denom (S u v : ℕ) : ℤ := 4 * (S:ℤ) * (u + (v:ℤ))

def checkRow (b w S : ℕ) (neg : Bool) (u : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | v::vs, x, y =>
    decide (scalar w (offset w) y 0 = parity neg * scalar b (offset b) x 0 / denom S u v)
      && checkRow b w S neg u vs (x >>> b) (y >>> w)

def checkRows (b w S : ℕ) (neg : Bool) (p : List ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | x::xs, us, ys =>
    checkRow b w S neg (us.headD 0) p x (ys.headD 0) &&
    checkRows b w S neg p xs us.tail ys.tail

variable {b w S n i j x y u : ℕ} {p us xs ys : List ℕ} {neg : Bool}

theorem checkRow.entry (h : checkRow b w S neg u p x y = true) (hj : j < p.length) :
    scalar w (offset w) y j = parity neg * scalar b (offset b) x j / denom S u (coordinate p j) := by
  induction p generalizing x y j with
  | nil => simp at hj
  | cons v vs ih =>
    rw [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa [coordinate] using h.1
    | succ j =>
      simpa only [scalar_step,coordinate,List.getElem?_cons_succ] using
        ih h.2 (Nat.lt_of_succ_lt_succ hj)

theorem checkRows.entry (h : checkRows b w S neg p xs us ys = true)
    (hi : i < xs.length) (hj : j < p.length) :
    val w ys i j = parity neg * val b xs i j /
      denom S (coordinate us i) (coordinate p j) := by
  induction xs generalizing i us ys with
  | nil => simp at hi
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have he := checkRow.entry h.1 hj
      cases us <;> cases ys <;> simpa [coordinate,val] using he
    | succ i =>
      have he := ih h.2 (Nat.lt_of_succ_lt_succ hi)
      simpa [val,coordinate] using he

def divideRow (b w S : ℕ) (neg : Bool) (u : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v::vs, x =>
    let a := parity neg * scalar b (offset b) x 0 / denom S u v
    (a + (offset w:ℤ)).toNat + (divideRow b w S neg u vs (x >>> b) <<< w)

def divideRows (b w S : ℕ) (neg : Bool) (p : List ℕ) (s : ℕ) (xs : List ℕ) : List ℕ :=
  List.zipWith (divideRow b w S neg · p ·) (p.drop s) xs

end Strip.Lanes

end SquareBand
