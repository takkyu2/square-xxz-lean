module

public import XXZ.Sheet.Strip.Propagate

/-!
# Joining the first sixteen environments

The first exposed auxiliary pair determines a fixed batch label.
The next physical columns act on all sixteen independent matrices.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

def together (a r d : ℕ) (xs : Slices) :=
  (List.range r).map fun i => transpose a r d 4 (xs.map fun x => x[i]?.getD 0)

def diagonalInput (a r : ℕ) (p : List ℕ) :=
  (List.range r).map fun i =>
    offset a * spaced a r + ((p[i]?.getD 0) <<< (i*a))


def symbol (r a : ℕ) (x : Rows) (tr : Bool) :=
  if tr then turnRows a r 7 x else x

variable {r a d : ℕ} {xs : Slices} {x p : Rows}

theorem together_length (a r d : ℕ) (xs : Slices) :
    (together a r d xs).length = r := by simp [together]

theorem together_eq (ha : 0 < a) (hd : r ≤ 2^d) (hx : xs.length = 16) (t : Fin 16) :
    plane r 16 a (together a r d xs) t = matrix r r a (xs[t.val]?.getD []) := by
  ext i j
  have hi : i.val < (List.range r).length := by simp
  let ys := xs.map fun x => x[i.val]?.getD 0
  have hl : ys.length = 16 := by simp [ys,hx]
  have ht : t.val < xs.length := by rw [hx];exact t.isLt
  have hh := transpose_digit ha hd (by rw [hl];decide : ys.length ≤ 2^4)
    (by rw [hl];exact t.isLt : t.val < ys.length) j.isLt
  conv at hh => lhs;rw [hl]
  unfold ys at hh
  rw [List.getElem_map] at hh
  simp only [plane,matrix,Matrix.of_apply,val,together,List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some,Option.getD_some,List.getElem_range,
    scalar,hh,List.getElem?_eq_getElem ht]

theorem symbol_matrix (hl : x.length = r) (hr : r ≤ 120) (a : ℕ) (tr : Bool) :
    matrix r r a (symbol r a x tr) = if tr then (matrix r r a x)ᵀ else matrix r r a x := by
  cases tr
  · rfl
  · ext i j
    simp only [symbol,ite_true,matrix,Matrix.of_apply, Matrix.transpose_apply, val, scalar]
    rw [turnRows_entry hl (show r ≤ 2^7 by omega) i.isLt j.isLt]

theorem diagonal_entry (ha : 0 < a) (hp : ∀ i : Fin r, p[i.val]?.getD 0 < offset a) :
    matrix r r a (diagonalInput a r p) = weights r p := by
  ext i j
  let f : ℕ → ℤ := fun k => (offset a:ℤ) + if k = i.val then (p[i.val]?.getD 0:ℤ) else 0
  have hf (k : ℕ) (_ : k < r) : 0 ≤ f k ∧ f k < 2^a := by
    have hx := hp i
    have he : (2:ℤ)^a = 2 * offset a := by
      rw [offset,Nat.cast_pow,Nat.cast_ofNat,← pow_succ',Nat.sub_add_cancel ha]
    unfold f
    split <;> omega
  have he : form a r f = (↑(offset a * spaced a r + ((p[i.val]?.getD 0) <<< (i.val*a))) : ℤ) := by
    unfold f
    rw [form_add,form_const ha, form,Nat.shiftLeft_eq]
    simp [Finset.sum_ite_eq',i.isLt,mul_comm a i.val]
  have hh := read hf j.isLt
  rw [he, Int.toNat_natCast] at hh
  have hi : i.val < (List.range r).length := by simp
  simp only [diagonalInput,matrix,Matrix.of_apply,val,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some,List.getElem_range,scalar,hh,weights,diagonal_apply,f]
  by_cases hi : i = j
  · simp [hi]
  · simp [hi,show j.val ≠ i.val from fun h => hi (Fin.ext h.symm)]

end Strip.Lanes

end SquareBand
