module

public import XXZ.Sheet.Strip.Matrix

/-!
# Exact stationarity products

For each physical label, recover both the entrance Gram matrix and
the density transported to the exit. The output coordinates are integers
before division by any of the physical scales.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

abbrev Slices := List (List ℕ)

def atSlice (r w : ℕ) (ss : Slices) (i : ℕ) : Rect r r :=
  matrix r r w (ss[i]?.getD [])

def sliceSum (r : ℕ) (F : List ℕ → List ℤ) : Slices → List ℤ
  | [] => List.replicate r 0
  | x::xs => List.zipWith (·+·) (F x) (sliceSum r F xs)

def gramPart (w b r d : ℕ) (x : List ℕ) :=
  times w x (extend w b r d (swap w r d d x))

def pushPart (w b r d : ℕ) (p x : List ℕ) :=
  times w (swap w r d d x) (scaled p (extend w b r d x))

def gramPayload (w b r d : ℕ) (ss : Slices) :=
  finish b r (sliceSum r (gramPart w b r d) ss)

def pushPayload (w b r d : ℕ) (p : List ℕ) (ss : Slices) :=
  finish b r (sliceSum r (pushPart w b r d p) ss)

def arrive (r w : ℕ) (ss : Slices) : Rect r r :=
  ∑ i ∈ range ss.length, atSlice r w ss i * (atSlice r w ss i)ᵀ

def depart (r w : ℕ) (p : List ℕ) (ss : Slices) : Rect r r :=
  ∑ i ∈ range ss.length, (atSlice r w ss i)ᵀ * (weights r p * atSlice r w ss i)

variable {w b r d : ℕ} {ss : Slices} {p : List ℕ}

theorem sliceSum_encodes {F : List ℕ → List ℤ} {G : List ℕ → Rect r r}
    (h : ∀ x ∈ ss, Encodes b (F x) (G x)) :
    Encodes b (sliceSum r F ss) (∑ i ∈ range ss.length, G (ss[i]?.getD [])) := by
  induction ss with
  | nil => simpa only [sliceSum, List.length_nil, range_zero, sum_empty] using Encodes.zero b r r
  | cons x xs ih =>
    rw [sliceSum, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    exact (h x List.mem_cons_self).add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem arrive_encodes (hw : 0 < w) (hb : w ≤ b) (hd : r ≤ 2^d)
    (hs : ∀ x ∈ ss, x.length = r) :
    Encodes b (sliceSum r (gramPart w b r d) ss) (arrive r w ss) := by
  apply sliceSum_encodes (G := fun x => matrix r r w x * (matrix r r w x)ᵀ)
  intro x hx
  have hl := hs x hx
  rw [← swap_matrix hw hd hd hl]
  exact (Encodes.extend hw hb hd (swap_length w r d d x)).times hl w

theorem depart_encodes (hw : 0 < w) (hb : w ≤ b) (hd : r ≤ 2^d)
    (hs : ∀ x ∈ ss, x.length = r) (hp : p.length = r) :
    Encodes b (sliceSum r (pushPart w b r d p) ss) (depart r w p ss) := by
  apply sliceSum_encodes (G := fun x => (matrix r r w x)ᵀ * (weights r p * matrix r r w x))
  intro x hx
  have hl := hs x hx
  rw [← swap_matrix hw hd hd hl]
  exact ((Encodes.extend hw hb hd hl).scaled hp).times (swap_length w r d d x) w

theorem sum_bound {f : ℕ → Rect r r} {n : ℕ} {c : ℤ}
    (h : ∀ t i j, |f t i j| ≤ c) (i j : Fin r) :
    |(∑ t ∈ range n, f t) i j| ≤ n * c := by
  rw [Matrix.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range n) fun t _ => h t i j

theorem arrive_bound (hw : 0 < w) (ss : Slices) (i j : Fin r) :
    |arrive r w ss i j| ≤ ss.length * (r * ((offset w:ℤ) * offset w)) := by
  exact sum_bound (fun t => cap_product (matrix_bound hw _) (fun i j => matrix_bound hw _ j i)) i j

theorem depart_bound {D : ℤ} (hw : 0 < w) (hp : ∀ i : Fin r, |(p[i.val]?.getD 0:ℤ)| ≤ D)
    (ss : Slices) (i j : Fin r) :
    |depart r w p ss i j| ≤ ss.length * (r * ((offset w:ℤ) * (D * offset w))) := by
  refine sum_bound (fun t => cap_product (fun i j => matrix_bound hw _ j i) ?_) i j
  intro i j
  rw [weights, diagonal_mul, abs_mul]
  exact mul_le_mul (hp i) (matrix_bound hw _ i j) (abs_nonneg _) ((abs_nonneg _).trans (hp i))

theorem gramPayload_eq (hw : 0 < w) (hb : w ≤ b) (hd : r ≤ 2^d)
    (hs : ∀ x ∈ ss, x.length = r)
    (hc : (ss.length:ℤ) * (r * ((offset w:ℤ) * offset w)) < offset b) :
    matrix r r b (gramPayload w b r d ss) = arrive r w ss :=
  (arrive_encodes hw hb hd hs).finish (hw.trans_le hb)
    (fun i j => lt_of_le_of_lt (arrive_bound hw _ i j) hc)

theorem pushPayload_eq {D : ℤ} (hw : 0 < w) (hb : w ≤ b) (hd : r ≤ 2^d)
    (hs : ∀ x ∈ ss, x.length = r) (hp : p.length = r)
    (hp' : ∀ i : Fin r, |(p[i.val]?.getD 0:ℤ)| ≤ D)
    (hc : (ss.length:ℤ) * (r * ((offset w:ℤ) * (D * offset w))) < offset b) :
    matrix r r b (pushPayload w b r d p ss) = depart r w p ss :=
  (depart_encodes hw hb hd hs hp).finish (hw.trans_le hb)
    (fun i j => lt_of_le_of_lt (depart_bound hw hp' _ i j) hc)

end Strip.Lanes

end SquareBand
