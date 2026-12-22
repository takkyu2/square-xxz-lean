module

public import XXZ.Sheet.Strip.Table

/-! Recombination of disjoint sets of physical symbols. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

def total (b : ℕ) (gs : List (List ℕ)) (i j : ℕ) : ℤ :=
  (gs.map fun g => val b g i j).sum

structure Bundle where
  slices : Slices
  input : List (List ℕ)
  output : List (List ℕ)

def combine (t u : Bundle) : Bundle :=
  ⟨t.slices ++ u.slices, t.input ++ u.input, t.output ++ u.output⟩

structure Consistent (r w b : ℕ) (p : List ℕ) (t : Bundle) : Prop where
  gram : ∀ i j : Fin r, total b t.input i j = arrive r w t.slices i j
  push : ∀ i j : Fin r, total b t.output i j = depart r w p t.slices i j

variable {w b r d : ℕ} {ss : Slices} {p : List ℕ}

theorem of_products {D : ℤ} (hw : 0 < w) (hb : w ≤ b) (hd : r ≤ 2^d)
    (hs : ss.all (fun x => x.length == r) = true) (hp : p.length = r)
    (hp' : ∀ i : Fin r, |(p[i.val]?.getD 0:ℤ)| ≤ D)
    (hc : (ss.length:ℤ) * (r * ((offset w:ℤ) * offset w)) < offset b)
    (hc' : (ss.length:ℤ) * (r * ((offset w:ℤ) * (D * offset w))) < offset b)
    {g f : List ℕ} (hg : gramPayload w b r d ss = g) (hf : pushPayload w b r d p ss = f) :
    Consistent r w b p ⟨ss,[g],[f]⟩ := by
  have hs' : ∀ x ∈ ss, x.length = r := by simpa using hs
  subst g f
  constructor
  · intro i j
    rw [← gramPayload_eq hw hb hd hs' hc]
    simp [total,matrix]
  · intro i j
    rw [← pushPayload_eq hw hb hd hs' hp hp' hc']
    simp [total,matrix]

theorem slice_append (r : ℕ) (f : List ℕ → Rect r r) (x y : Slices) :
    (∑ i ∈ range (x++y).length, f ((x++y)[i]?.getD [])) =
    (∑ i ∈ range x.length, f (x[i]?.getD [])) +
    ∑ i ∈ range y.length, f (y[i]?.getD []) := by
  rw [List.length_append, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [List.getElem?_append_left (mem_range.mp hi)]
  · refine sum_congr rfl fun i _ => ?_
    rw [List.getElem?_append_right (by omega : x.length ≤ x.length + i), Nat.add_sub_cancel_left]

theorem total_append (b : ℕ) (x y : List (List ℕ)) (i j : ℕ) :
    total b (x++y) i j = total b x i j + total b y i j := by simp [total]

theorem Consistent.combine {t u : Bundle}
    (ht : Consistent r w b p t) (hu : Consistent r w b p u) :
    Consistent r w b p (Lanes.combine t u) := by
  have ha : arrive r w (t.slices ++ u.slices) = arrive r w t.slices + arrive r w u.slices :=
    slice_append r (fun x => matrix r r w x * (matrix r r w x)ᵀ) _ _
  have hd : depart r w p (t.slices ++ u.slices) =
      depart r w p t.slices + depart r w p u.slices :=
    slice_append r (fun x => (matrix r r w x)ᵀ * (weights r p * matrix r r w x)) _ _
  constructor
  · intro i j
    simp only [Lanes.combine, total_append, ht.gram, hu.gram, ha, Matrix.add_apply]
  · intro i j
    simp only [Lanes.combine, total_append, ht.push, hu.push, hd, Matrix.add_apply]

end Strip.Lanes

end SquareBand
