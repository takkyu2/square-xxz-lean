module

public import XXZ.LoomRoot

/-!
# Keeping the two low patterns while the high parts agree on both copies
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

set_option exponentiation.threshold 1024

variable (h : ∀ i : Site, p.Suitable i)

def highAt (i : ℕ) : High := Fin.ofNat 13 i
theorem high_eq (i : High) : highAt i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def stepInto (f : Chart) (b c : Small) (E : High → Rows) (a : ℕ) (x y : Wide) :=
  p.walk (f b ∘ highAt) (f c ∘ highAt) (E ∘ highAt) 13 a x y

theorem stepInto_ok (f : Chart) (b c : Small) (E : High → Rows) (hb : budget a)
    (A : High → RM 19) (hs : ∀ i : High, Packs a d (E i) (dress (p.large h) (A i))) (x y : Wide) :
    Packs (a+96) (d+64) (p.stepInto f b c E a x y)
      (∑ i, reach (p.large h) (A i) x (f b i) (f c i) y) := by
  have hz (i : High) : sized ((E ∘ highAt) i) := fun _ => (hs _).1
  have hw := p.walk_ok h (f b ∘ highAt) (f c ∘ highAt) (E ∘ highAt) (d:=d) hb
    (by decide : 13 ≤ 89) hz x y
  refine ⟨hw.1,Eq.trans ?_ hw.2⟩
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,high_eq,as_eq (hs i).1,← (hs i).2]
  rfl

def forks (f : Chart) (R : Roots) (x y : Tail) (i : High) :=
  p.stepInto f x.1 y.1 (R x.1 y.1) 146 (f x.2 i) (f y.2 i)

def Forked (k : ℕ) (u : ℤ) (f : Chart) (F : Forks) (x y : Tail) (i : High) :=
  Packs 242 179 (F x y i) (dress (p.large h)
    (secondBranch (p.bundle h) p.display k f u x y i))

theorem fork_checked {u : ℤ} {f : Chart} {R : Roots} {F : Forks} {x y : Tail} {i : High}
    (hr : ∀ r, p.Rooted h k u f R x.1 y.1 r)
    (he : both 242 (p.forks f R x y i) (F x y i)) :
    p.Forked h k u f F x y i := by
  exact p.both_packs h (p.stepInto_ok h f x.1 y.1 (R x.1 y.1)
    (by decide : budget 146) (firstBranch (p.bundle h) p.display k f u x.1 y.1) hr
    (f x.2 i) (f y.2 i)) he

def leaves (f : Chart) (F : Forks) (x y : Branch) (i : High) :=
  p.stepInto f x.2.2 y.2.2 (F x.2 y.2) 242 (f x.1 i) (f y.1 i)

theorem leaf_read {u : ℤ} {f : Chart} {F : Forks} {x y : Branch} {i : High}
    (hf : ∀ r, p.Forked h k u f F x.2 y.2 r) :
    Packs 338 243 (p.leaves f F x y i) (leg (p.bundle h) p.display k f u x y i) := by
  exact p.stepInto_ok h f x.2.2 y.2.2 (F x.2 y.2)
    (by decide : budget 242) (secondBranch (p.bundle h) p.display k f u x.2 y.2) hf
    (f x.1 i) (f y.1 i)

end Board

end XY.Square.Weld.Loom
