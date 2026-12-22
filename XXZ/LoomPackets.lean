module

public import XXZ.LoomMask

/-!
# Word concatenation and the order of the 4693 summands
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

def lineUp (a k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => stick a k (f 0) (lineUp a k (fun j => f (j+1)) i)

theorem digit_lineUp {a k i j : ℕ} (f : ℕ → ℕ) (hi : i < n) (hj : j < k) :
    SquareBand.Gram.digit a (lineUp a k f n) (k*i+j) = SquareBand.Gram.digit a (f i) j := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [lineUp,mul_zero,zero_add,stick_lo hj]
    | succ i =>
      rw [lineUp,show k*(i+1)+j = k+(k*i+j) by ring,stick_hi,ih _ (by omega)]

abbrev Packet := High → ℕ

def joined (X : Packet) := lineUp 64 361 (X ∘ Board.highAt) 13

def get (X : Packet) (z : Index) := entry 64 (X z.1) (z.2.1.val*19+z.2.2.val)

theorem joined_entry (X : Packet) (z : Index) : entry 64 (joined X) (address z) = get X z := by
  rcases z with ⟨r,i,j⟩
  have ht : i.val*19+j.val < 361 := by omega
  simp only [joined,address,get,entry]
  rw [add_assoc,Nat.mul_comm 19,digit_lineUp _ r.isLt ht,Function.comp_apply,Board.high_eq]

theorem sum_address (f : ℕ → ℤ) :
    (∑ j ∈ range 4693, f j) = ∑ i : Index, f (address i) := by
  symm
  refine sum_bij (fun i _ => address i) (fun i _ => mem_range.mpr (address_lt i))
    (fun i _ j _ hi => address_inj hi) ?_ (fun i _ => rfl)
  intro i hi
  have ht := mem_range.mp hi
  exact ⟨(⟨i/361,by omega⟩,⟨i%361/19,by omega⟩,⟨i%19,by omega⟩),mem_univ _,by
    simp only [address]; omega⟩

def loadForward (X : Packet) := direct 64 160 4693 13 (joined X)

def loadBack (X : Packet) :=
  initial 64 160 4693 13 4693 (joined X)

theorem loadForward_eq (X : Packet) : loadForward X = forward 160 address (get X) := by
  rw [loadForward,direct_eq (by decide) (by decide) (by decide),sum_address,forward]
  simp only [joined_entry]

theorem loadBack_eq (X : Packet) : loadBack X = backward 160 4693 address (get X) := by
  rw [loadBack,reflected_eq (by decide) (by decide) (by decide),sum_address,backward]
  simp only [joined_entry]

end Contraction

end XY.Square.Weld.Loom
