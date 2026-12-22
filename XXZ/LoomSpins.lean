module

public import XXZ.LoomValues

/-!
# Binary columns with vertical and horizontal exclusion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

def marked (i k : ℕ) := Nat.blt k 9 && (p.bits i).testBit k

def display (i : Site) (k : ℕ) : ℤ := if p.marked i k then 1 else 0

def allowed (i : ℕ) := (Test.each 9 fun k => !(p.marked i k && p.marked i (k+1))) &&
  Test.each 89 fun j => (p.jump i j).isEmpty || (p.bits i &&& p.bits j) == 0

theorem display_binary (i : Site) (k : ℕ) :
    p.display i k = 0 ∨ p.display i k = 1 := by
  unfold display
  split <;> simp

theorem display_short (i : Site) (k : ℕ) (hk : 8 < k) : p.display i k = 0 := by
  simp [display,marked,Nat.blt_eq,show ¬ k < 9 by omega]

theorem permitted (h : ∀ i : Site, p.Suitable i) (ha : ∀ i : Site, p.allowed i) :
    (p.bundle h).Allowed p.display 8 := by
  refine ⟨p.display_binary,p.display_short,?_,?_⟩
  · intro i _ k
    by_cases hk : k < 9
    · have hu := Test.each_iff.mp (Bool.and_eq_true _ _ |>.mp (ha i)).1 ⟨k,hk⟩
      change (!(p.marked i k && p.marked i (k+1))) = true at hu
      cases hh : p.marked i k <;> simp [hh,display] at hu ⊢
      exact hu
    exact Or.inl (p.display_short i k (by omega))
  intro i j hn k
  have hu := Test.each_iff.mp (Bool.and_eq_true _ _ |>.mp (ha i)).2 j
  rw [Bool.or_eq_true,beq_iff_eq] at hu
  rcases hu with hu|hu
  · have he : p.jump i j = [] := by simpa using hu
    exact False.elim (hn (by ext a b; simp [bundle,M,link,he,liftInt]))
  have hv := congrArg (fun x : ℕ => x.testBit k) hu
  simp only [Nat.testBit_and,Nat.zero_testBit] at hv
  cases hx : (p.bits i).testBit k <;> simp [hx,display,marked] at hv ⊢
  simp [hv]

end Board

end XY.Square.Weld.Loom
