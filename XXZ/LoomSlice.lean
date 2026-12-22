module

public import XXZ.LoomConvolve

/-!
# Forward and reflected intervals of one packed integer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {n w : ℕ}

open SquareBand.Gram

namespace Contraction
variable {I : Type} [Fintype I]

variable {a d l : ℕ}

def direct (a w n d x : ℕ) :=
  linear w n (offset a) (enlarge a w n d x)

def reversed (a w n d x : ℕ) :=
  (packedLanes a w n d (Lanes.spread a w d 1 x)).backward

def initial (a w n d l x : ℕ) :=
  linear w l (offset a) (Lanes.normal w l (reversed a w n d x))

theorem direct_eq (hw : 0 < w) (ha : a ≤ w) (hd : n ≤ 2^d) (x : ℕ) :
    direct a w n d x = ∑ j ∈ range n, entry a x j * (2:ℤ)^(w*j) := by
  rw [direct,encode hw (enlarge_bound ..),form]
  exact sum_congr rfl fun i hi => by rw [Lanes.scalar,enlarge_digit ha hd (mem_range.mp hi)]; rfl

theorem initial_eq (hw : 0 < w) (ha : a ≤ w) (hd : n ≤ 2^d) (hl : l ≤ n) (x : ℕ) :
    initial a w n d l x =
      ∑ j ∈ range l, entry a x (n-1-j) * (2:ℤ)^(w*j) := by
  have hm : Lanes.normal w l (reversed a w n d x) < 2^(w*l) := by
    rw [Lanes.normal,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [initial,encode hw hm,form]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Lanes.scalar,normal_digit hi',reversed,bwd_digit hd (hi'.trans_le hl)]
  change ((SquareBand.Gram.digit w (enlarge a w n d x) (n-1-i):ℤ) - offset a) * _ = _
  rw [enlarge_digit ha hd (by omega : n-1-i < n)]
  rfl

theorem reflected_eq (hw : 0 < w) (ha : a ≤ w) (hd : n ≤ 2^d) (x : ℕ) :
    initial a w n d n x =
      ∑ j ∈ range n, entry a x j * (2:ℤ)^(w*(n-1-j)) := by
  rw [initial_eq hw ha hd le_rfl]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  simp only [show n-1-(n-1-j) = j by omega]

end Contraction

end XY.Square.Weld.Loom
