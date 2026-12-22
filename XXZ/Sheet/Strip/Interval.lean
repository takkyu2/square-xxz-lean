module

public import XXZ.Sheet.Strip.Division

/-!
# Assembly of boundary certificates

Every row has two independent checks. The row must implement Euclidean
division of its actual weighted Gram entries and its absolute sum must
be small. Appending intervals preserves both properties.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

def rowSpec (n a w S : ℕ) (p q : List ℕ) (i x : ℕ) : Prop :=
  (∀ (hi : i < n) (j : Fin n), scalar w (offset w) x j = gramW n a p q ⟨i,hi⟩ j /
    denom S (coordinate p i) (coordinate p j)) ∧
  ∑ j : Fin n, |scalar w (offset w) x j| ≤ 44 * (S:ℤ)

structure Interval (n a w S : ℕ) (p q : List ℕ) (s k : ℕ) (z : List ℕ) : Prop where
  length : z.length = k
  spec : ∀ i < k, rowSpec n a w S p q (s+i) (z[i]?.getD 0)

variable {n a w S s k t l b d D r : ℕ} {p q x y z : List ℕ}

theorem Interval.join (h : Interval n a w S p q s k x)
    (h' : Interval n a w S p q (s+k) l y) :
    Interval n a w S p q s (k+l) (x ++ y) := by
  refine ⟨by rw [List.length_append,h.length,h'.length],fun i hi => ?_⟩
  by_cases he : i < k
  · rw [List.getElem?_append_left (by rw [h.length];exact he)]
    exact h.spec i he
  · rw [List.getElem?_append_right (by rw [h.length]; omega), h.length]
    have hh := h'.spec (i-k) (by omega)
    rwa [show s+k+(i-k) = s+i by omega] at hh

theorem Interval.chunk {neg : Bool} (ha : 0 < a) (hb : a ≤ b) (hd : n ≤ 2^d)
    (hw : 0 < w) (hr : w ≤ r)
    (hp : p.length = n) (ht : weightTest D p = true) (hq : q.length = n) (hs : s+k ≤ n)
    (hc : (n:ℤ) * ((offset a:ℤ) * (D * offset a)) < offset b)
    (hv : (n:ℤ)*offset w < 2^r-1)
    (hqt : (matrix n n a q)ᵀ = parity neg • matrix n n a q)
    (hy : weightedPart a b n d s k p q = y)
    (hz : z.length = k) (he : checkRows b w S neg p y (p.drop s) z = true)
    (hm : within w r n (44 * (S:ℤ)) (expanded w r d n z) = true) :
    Interval n a w S p q s k z := by
  refine ⟨hz,fun i hi => ⟨?_,expanded_bound hw hr hd hz hv hm ⟨i,hi⟩⟩⟩
  intro _ j
  have hi' : i < y.length := by rw [(weightedPart_eq ha hb hd hp ht hq hs hc hy).1]; exact hi
  have hj : j.val < p.length := by rw [hp]; exact j.isLt
  have hx := checkRows.entry he hi' hj
  rw [weightedPart_entry ha hb hd hp ht hq hs hc hqt hy ⟨i,hi⟩ j] at hx
  simpa only [val,coordinate,List.getElem?_drop] using hx

theorem Interval.value (h : Interval n a w S p q 0 n z) (i j : Fin n) :
    matrix n n w z i j =
      gramW n a p q i j / denom S (coordinate p i) (coordinate p j) := by
  have he := h.spec i i.isLt
  rw [zero_add] at he
  exact he.1 i.isLt j

theorem Interval.bound (h : Interval n a w S p q 0 n z) (i : Fin n) :
    ∑ j, |matrix n n w z i j| ≤ 44 * (S:ℤ) :=
  (h.spec i i.isLt).2

end Strip.Lanes

end SquareBand
