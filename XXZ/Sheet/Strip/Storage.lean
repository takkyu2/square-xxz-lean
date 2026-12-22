module

public import XXZ.Sheet.Strip.Transpose

/-! Row storage for exact signed matrix products. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

def offset (w : ℕ) : ℕ := 2^(w-1)

def val (w : ℕ) (xs : List ℕ) (i j : ℕ) : ℤ :=
  scalar w (offset w) (xs[i]?.getD 0) j

def splitRows (w m n x : ℕ) : List ℕ :=
  (List.range m).map (digit (n*w) x)

def swap (w n d k : ℕ) (xs : List ℕ) : List ℕ :=
  splitRows w n xs.length (transpose w n d k xs)

@[simp] theorem split_length (w m n x : ℕ) :
    (splitRows w m n x).length = m := by simp [splitRows]

@[simp] theorem swap_length (w n d k : ℕ) (xs : List ℕ) :
    (swap w n d k xs).length = n := by simp [swap]

theorem split_at {m n i j : ℕ} (hi : i < m) (hj : j < n) (w x : ℕ) :
    val w (splitRows w m n x) i j = scalar w (offset w) x (i*n+j) := by
  have h : i < (List.range m).length := by simpa
  rw [val, splitRows, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, List.getElem_range, scalar, nested hj, scalar]

theorem swap_at {w n d k : ℕ} {xs : List ℕ} (hw : 0 < w) (hd : n ≤ 2^d)
    (hk : xs.length ≤ 2^k) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    val w (swap w n d k xs) j i = val w xs i j := by
  rw [swap, split_at hj hi, scalar, transpose_digit hw hd hk hi hj,
    val, scalar, List.getElem?_eq_getElem hi, Option.getD_some]

theorem scalar_bound {w : ℕ} (hw : 0 < w) (x j : ℕ) :
    |scalar w (offset w) x j| ≤ (offset w : ℤ) := by
  have hh : digit w x j < 2^w := Nat.mod_lt _ (by positivity)
  have ho : 2^w = 2 * offset w := by
    rw [offset, ← pow_succ', Nat.sub_add_cancel hw]
  rw [ho] at hh
  rw [scalar, abs_le]
  omega

theorem val_bound {w : ℕ} (hw : 0 < w) (xs : List ℕ) (i j : ℕ) :
    |val w xs i j| ≤ (offset w : ℤ) := scalar_bound hw _ _

def extend (w b n d : ℕ) (xs : List ℕ) : List ℤ :=
  xs.map fun x => linear b n (offset w) (enlarge w b n d x)

@[simp] theorem extend_length (w b n d : ℕ) (xs : List ℕ) :
    (extend w b n d xs).length = xs.length := by simp [extend]

theorem extend_at {w b n d : ℕ} (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d)
    {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (extend w b n d xs)[i]?.getD 0 = form b n (val w xs i) := by
  rw [extend, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, encode (by omega) (enlarge_bound _ _ _ _ _)]
  rw [form, form]
  refine sum_congr rfl fun j hj => ?_
  rw [scalar, enlarge_digit hb hd (mem_range.mp hj), val, scalar, List.getElem?_eq_getElem hi,
    Option.getD_some]

end Strip.Lanes

end SquareBand
