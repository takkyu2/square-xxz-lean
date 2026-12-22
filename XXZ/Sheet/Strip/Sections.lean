module

public import XXZ.Sheet.Strip.Origin

/-!
# A dot product in short sections

The two virtual indices are treated separately in the evaluator, so
the short input word need not be shifted through 14400 lanes. The
mathematical value is a single product of a row and a tall matrix.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset Matrix

def sections (a k : ℕ) : Rows → ℕ
  | [] => 0
  | x :: xs => stick a k x (sections a k xs)

def zipped (a : ℕ) (xs : Rows) (vs : Slices) := (List.zipWith (sumProd a) xs vs).sum

variable {k a t i j : ℕ} {ys xs : Rows} {vs : Slices}

theorem sumProd_as_sum (a x : ℕ) (ys : Rows) :
    sumProd a x ys = ∑ i ∈ range ys.length, digit a x i * (ys[i]?.getD 0) := by
  induction ys generalizing x with
  | nil => simp [sumProd]
  | cons y ys ih =>
    rw [sumProd_cons, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [digit,digit,← Nat.shiftRight_add,Nat.mul_succ,add_comm a]

theorem sumProd_stick (hy : ys.length = k) (a x y : ℕ) (ws : Rows) :
    sumProd a (stick a k x y) (ys ++ ws) = sumProd a x ys + sumProd a y ws := by
  rw [sumProd_as_sum,sumProd_as_sum,sumProd_as_sum,List.length_append, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [List.getElem?_append_left (mem_range.mp hi),stick_lo (hy ▸ mem_range.mp hi)]
  · refine sum_congr rfl fun j _ => ?_
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hy,stick_hi]

theorem sections_digit (hi : i < xs.length) (hj : j < k) (a : ℕ) :
    digit a (sections a k xs) (i*k+j) = digit a (xs[i]?.getD 0) j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rw [sections,zero_mul,zero_add,stick_lo hj,List.getElem?_cons_zero,Option.getD_some]
    | succ i =>
      rw [sections,Nat.succ_mul,add_comm (i*k),add_assoc,stick_hi,List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem zipped_eq (hl : xs.length = vs.length) (hy : ∀ y ∈ vs, y.length = k) (a : ℕ) :
    zipped a xs vs = sumProd a (sections a k xs) vs.flatten := by
  induction vs generalizing xs with
  | nil =>
    have hh : xs = [] := List.eq_nil_of_length_eq_zero hl
    simp [hh, zipped,sumProd]
  | cons y vs ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_inj] at hl
      rw [List.forall_mem_cons] at hy
      rw [sections,List.flatten_cons,sumProd_stick hy.1,← ih hl hy.2]
      simp [zipped]

def tagged (b : ℕ) (ys : Slices) := ys.map (fun y => y.map (tagLane b))

def finishDot (a c b n k s z : ℕ) :=
  (offset b + offset a * k * offset c) * spaced b n + (z >>> b) -
    (offset a * s + mass c b z * spaced b n)

def evalDot (a c b n m k s : ℕ) (xs : Rows) (vs : Slices) :=
  finishDot a c b n (m*k) s (zipped a xs vs)

theorem evalDot_eq {s m b : ℕ} {ys : Slices}
    (hx : xs.length = m) (hl : ys.length = m) (hy : ∀ y ∈ ys, y.length = k)
    (hs : ys.flatten.sum = s) (hv : tagged b ys = vs) (a c n : ℕ) :
    evalDot a c b n m k s xs vs = fastRow a c b n (sections a k xs) ys.flatten := by
  subst s vs
  rw [evalDot,zipped_eq (k:=k) (by simp [tagged,hl,hx]),tagged,← List.map_flatten,
    fastRow,finishDot,stack_length hy,hl]
  simpa [tagged] using hy

end Strip.Lanes

end SquareBand
