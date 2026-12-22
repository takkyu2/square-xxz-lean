module

public import XXZ.LoomCheck

/-!
# Packed sums with an explicit bound for the carries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

def combine (r n : ℕ) (T : ℕ → List ℤ) : List ℤ :=
  (List.range n).foldl (fun xs j => List.zipWith (·+·) xs (T j)) (List.replicate r 0)

theorem combine_ok (T : ℕ → List ℤ) (A : ℕ → ZM r)
    (hT : ∀ i < n, Encodes b (T i) (A i)) :
    Encodes b (combine r n T) (∑ i : Fin n, A i) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => rw [sum_range_zero]; exact Encodes.zero ..
  | succ n ih =>
    rw [combine,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      sum_range_succ]
    exact (ih (fun i hi => hT i (by omega))).add (hT n (by omega))

def link (r : ℕ) (x : Rows) : ZM r := if x = [] then 0 else block r 32 x

def transfer (r : ℕ) (x y z : Rows) :=
  if x.isEmpty then List.replicate r (0:ℤ)
  else extend 128 144 r 5 (mult r 88 32 128 (mult r 32 50 88 x y) z)

def matching (r : ℕ) (x z : Rows) :=
  if x.isEmpty then z.isEmpty
  else x.length == r && trans r 32 x == z

theorem matching_ok (hr : 0 < r) (hu : r ≤ 32) (h : matching r x z) :
    (link r x)ᵀ = link r z := by
  by_cases hx : x = []
  · simp [matching,hx] at h
    simp [link,hx,h]
  simp [matching,hx] at h
  have hz : z.length = r := by rw [← h.2,trans_size]
  have hz' : z ≠ [] := fun hh => by simp [hh] at hz; omega
  rw [link,link,ite_eq_right hx,ite_eq_right hz',← trans_value (by decide) hu h.1,h.2]

theorem transfer_ok (hr : 0 < r) (hu : r ≤ 32) (hy : y.length = r)
    (h : matching r x z) :
    Encodes 144 (transfer r x y z) (link r x * block r 50 y * link r z) ∧
    ∀ i j, |(link r x * block r 50 y * link r z) i j| ≤ (offset 128:ℤ) := by
  by_cases hx : x = []
  · simp only [transfer,hx,List.isEmpty_nil,↓reduceIte,link,zero_mul]
    exact ⟨Encodes.zero ..,fun _ _ => by simp⟩
  simp [matching,hx] at h
  have hz : z.length = r := by rw [← h.2,trans_size]
  have hz' : z ≠ [] := fun hh => by simp [hh] at hz; omega
  have ht := mult_ok (by decide : space 32 50 88) hu h.1 hy
  have hv := mult_ok (by decide : space 88 32 128) hu ht.1 hz
  simp only [transfer,ite_eq_right (show ¬x.isEmpty by simpa),
    link,ite_eq_right hx,ite_eq_right hz',← ht.2,← hv.2]
  exact ⟨Encodes.extend (by decide : 0 < 128) (by decide : 128 ≤ 144) (d:=5) hu hv.1,
    matrix_bound (by decide : 0 < 128) _⟩

end XY.Square.Weld.Loom
