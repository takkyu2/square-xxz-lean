module

public import XXZ.Sheet.Strip.Partial

/-!
# Vertical assembly of rectangular Gram certificates

Each leaf describes a disjoint block of input rows. The exact sum of
the Gram matrices is the Gram matrix of the concatenated rows.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Matrix Finset

def normal (b n x : ℕ) : ℕ := x % (1 <<< (b*n))

def unpackRows (b n : ℕ) (xs : List ℕ) : List ℤ :=
  xs.map fun x => linear b n (offset b) (normal b n x)

def mergeRows (b n : ℕ) (gs : Slices) : List ℕ :=
  finish b n (sliceSum n (unpackRows b n) gs)

def columnGram (n w : ℕ) (x : List ℕ) :=
  (matrix x.length n w x)ᵀ * matrix x.length n w x

structure Matches (n w b : ℕ) (x g : List ℕ) : Prop where
  length : g.length = n
  equal : matrix n n b g = columnGram n w x

variable {w b d n m k : ℕ} {x y g : List ℕ}

theorem normal_digit {i : ℕ} (hi : i < n) (b x : ℕ) :
    digit b (normal b n x) i = digit b x i := by
  rw [normal, Nat.shiftLeft_eq, one_mul, mul_comm b n]
  simpa [digit] using nested hi b x 0

theorem unpackRows_encodes (hb : 0 < b) (hl : x.length = m) :
    Encodes b (unpackRows b n x) (matrix m n b x) := by
  refine ⟨val b x,⟨by simp [unpackRows,hl], ?_⟩, fun _ _ => rfl⟩
  intro i hi
  have hx : i < x.length := hl.symm ▸ hi
  have hh : normal b n x[i] < 2^(b*n) := by
    rw [normal, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [unpackRows, List.getElem?_map, List.getElem?_eq_getElem hx, Option.map_some,
    Option.getD_some, encode hb hh, form, form]
  refine sum_congr rfl fun j hj => ?_
  rw [scalar, normal_digit (mem_range.mp hj), val, scalar,
    List.getElem?_eq_getElem hx, Option.getD_some]

theorem columnGram_entry (n w : ℕ) (x : List ℕ) (i j : Fin n) :
    columnGram n w x i j = ∑ t ∈ range x.length, val w x t i * val w x t j := by
  rw [columnGram, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem columnGram_append (n w : ℕ) (x y : List ℕ) :
    columnGram n w (x ++ y) = columnGram n w x + columnGram n w y := by
  ext i j
  simp only [Matrix.add_apply, columnGram_entry, List.length_append, sum_range_add]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    simp only [val, List.getElem?_append_left (mem_range.mp ht)]
  · refine sum_congr rfl fun t _ => ?_
    simp only [val, List.getElem?_append_right (by omega : x.length ≤ x.length + t),
      Nat.add_sub_cancel_left]

theorem columnGram_bound (hw : 0 < w) (x : List ℕ) (i j : Fin n) :
    |columnGram n w x i j| ≤ x.length * ((offset w : ℤ) * offset w) :=
  cap_product (fun t s => matrix_bound hw x s t) (matrix_bound hw x) i j

theorem finish_length {A : Rect m n} {ys : List ℤ} (h : Encodes b ys A) :
    (finish b n ys).length = m := by
  obtain ⟨f,hf,_⟩ := h
  simp [finish,hf.1]

theorem Matches.part (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d)
    (hk : x.length ≤ 2^k)
    (hc : (x.length:ℤ) * ((offset w:ℤ) * offset w) < offset b)
    (hg : partialGram w b n d k x = g) : Matches n w b x g := by
  have h := (Encodes.extend hw hb hd (show x.length = x.length from rfl)).times
    (swap_length w n d k x) w
  rw [swap_matrix hw hd hk rfl] at h
  subst g
  exact ⟨finish_length h, h.finish (hw.trans_le hb)
    (fun i j => (columnGram_bound hw x i j).trans_lt hc)⟩

theorem Matches.collect {xs gs : Slices} (hb : 0 < b)
    (h : List.Forall₂ (Matches n w b) xs gs) :
    Encodes b (sliceSum n (unpackRows b n) gs) (columnGram n w xs.flatten) := by
  induction h with
  | nil =>
    have h₀ : columnGram n w [] = 0 := by ext i j; simp [columnGram_entry]
    rw [List.flatten_nil,h₀]
    exact Encodes.zero b n n
  | cons hh _ ih =>
    rw [List.flatten_cons, columnGram_append, ← hh.equal, sliceSum]
    exact (unpackRows_encodes hb hh.length).add ih

theorem Matches.merge {xs gs : Slices} (hw : 0 < w) (hb : 0 < b)
    (h : List.Forall₂ (Matches n w b) xs gs)
    (hc : (xs.flatten.length:ℤ) * ((offset w:ℤ) * offset w) < offset b)
    (hg : mergeRows b n gs = g) : Matches n w b xs.flatten g := by
  have he := Matches.collect hb h
  subst g
  exact ⟨finish_length he, he.finish hb (fun i j =>
    (columnGram_bound hw _ i j).trans_lt hc)⟩

end Strip.Lanes

end SquareBand
