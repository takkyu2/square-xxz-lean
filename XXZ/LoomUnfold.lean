module

public import XXZ.LoomFan

/-!
# Sum over the three traced parts of a branch starting from the outer column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)

variable {β : Type} [Fintype β] (f : Small → High → α ⊕ β)


def firstBranch (u : ℤ) (x y : Small) (i : High) :=
  ∑ c : Letter b k u, arm (p.extend β) (.inl c.val) (f x i) (f y i)

def secondBranch (u : ℤ) (x y : Tail) (j : High) :=
  ∑ i, reach (p.extend β) (firstBranch p b k f u x.1 y.1 i)
    (f x.2 j) (f x.1 i) (f y.1 i) (f y.2 j)

def leg (u : ℤ) (x y : Branch) (h : High) :=
  ∑ j, reach (p.extend β) (secondBranch p b k f u x.2 y.2 j)
    (f x.1 h) (f x.2.2 j) (f y.2.2 j) (f y.1 h)

omit [DecidableEq I] in
theorem leg_eq (u : ℤ) (x y : Branch) (h : High) :
    (∑ c : Hidden b k u, wing (p.extend β) (traceSide f x.2 c) (traceSide f y.2 c)
        (f x.1 h) (f y.1 h)) = leg p b k f u x y h := by
  simp only [Fintype.sum_prod_type,wing,traceSide]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Letter b k u)) (t:=univ (α:=High))]
  rw [sum_comm]
  simp only [reach_sum]
  rfl

def atLeft (x : Visible) : Branch := (x.1,x.2.1)
def atRight (x : Visible) : Branch := (x.1,x.2.2)

def paired (u v : ℤ) (x y : Visible) :=
  ∑ h, clasp (p.extend β)
    (leg p b k f u (atLeft y) (atLeft x) h)
    (leg p b k f v (atRight x) (atRight y) h)

theorem window_entry {J : Type} (a : J → Visible) (l r : Wing ℤ) (i j : J) :
    (p.extend β).localSum (windowV (b:=b) (k:=k) (l:=l) (r:=r) f a) i j =
      paired p b k f l.1 r.1 (a i) (a j) := by
  rw [Bundle.localSum,Matrix.of_apply,Fintype.sum_prod_type,paired]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  rw [← leg_eq,← leg_eq,← clasp_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  exact localV (p.extend β) (a:=traceSide f (a i).2.1 c) (b:=traceSide f (a j).2.1 c)
    (c:=traceSide f (a i).2.2 d) (d:=traceSide f (a j).2.2 d) rfl rfl
    (f (a i).1 h) (f (a j).1 h)

end XY.Square.Weld.Loom
