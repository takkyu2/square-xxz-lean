module

public import XXZ.FilmFold

/-!
# Doubling an open strip of interacting rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


def lastIx (n : ℕ) [NeZero n] : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
def tip (n : ℕ) [NeZero n] (b : Bool) : Fin n := if b then lastIx n else 0

def rung (F : Half I X) (i j : Fin n) : Mat (Fin n → X) :=
  ∑ a, atOne i (F.port a) * atOne j (F.port a)

def grow (F : Half I X) (n : ℕ) [NeZero n] : Slab I (Fin n → X) :=
  ⟨(∑ i : Fin n, atOne i F.core) - ∑ i : Span n, rung F (fromIx i) (toIx i),
    fun b i => atOne (tip n b) (F.port i)⟩

theorem move_west_rung (F : Half I X) (i : Span n) :
    move (fold n X) (rung F (fromIx (inWest i)) (toIx (inWest i))) =
      onLeft (Fin n → X) (Fin n → X) (rung F (fromIx i) (toIx i)) := by
  simp only [rung,(span_west i).1,(span_west i).2,map_sum,map_mul,move_west]
  simp only [← map_mul,atOne_comm (from_ne_to i).symm]

theorem move_east_rung (F : Half I X) (i : Span n) :
    move (fold n X) (rung F (fromIx (inEast i)) (toIx (inEast i))) =
      onRight (Fin n → X) (Fin n → X) (rung F (fromIx i) (toIx i)) := by
  simp only [rung,(span_east i).1,(span_east i).2,map_sum,map_mul,move_east]

theorem move_middle [NeZero n] (F : Half I X) :
    move (fold n X) (rung F (fromIx (mid (n := n))) (toIx (mid (n := n)))) =
      ∑ a, atOne (0 : Fin n) (F.port a) ⊗ₖ atOne (0 : Fin n) (F.port a) := by
  simp only [rung,(span_mid (n := n)).1,(span_mid (n := n)).2,map_sum,map_mul,
    move_west,move_east,tensor_lr]

theorem grow_core [NeZero n] (F : Half I X) :
    move (fold n X) (grow F (n+n)).core = (grow F n).doubled.core := by
  change move (fold n X) ((∑ i : Fin (n+n), atOne i F.core) -
    ∑ i : Span (n+n), rung F (fromIx i) (toIx i)) = _
  rw [sum_rows,sum_span]
  simp only [map_sub,map_add,map_sum,move_west_rung,move_east_rung,move_middle,move_west,move_east,
    Slab.doubled,Bath.join,Slab.half,grow,tip,Bool.false_eq_true,ite_false]
  rw [← onLeft_eq,← onRight_eq]
  simp only [map_sub,map_sum]
  abel

theorem grow_port [NeZero n] (F : Half I X) (b : Bool) (i : I) :
    move (fold n X) ((grow F (n+n)).port b i) = (grow F n).doubled.port b i := by
  have hn := NeZero.pos n
  have h₀ : (0 : Fin (n+n)) = west (lastIx n) := by
    apply Fin.ext; simp [west,lastIx,Fin.val_rev]; omega
  have h₁ : lastIx (n+n) = east (lastIx n) := by
    apply Fin.ext; simp [east,lastIx]; omega
  cases b <;> simp only [grow,Slab.doubled,tip,Bool.false_eq_true,ite_true,ite_false,
    h₀,h₁,move_west,move_east,onLeft_eq,onRight_eq]

theorem grow_step [NeZero n] (F : Half I X) (L : Half I Y) (R : Half I Y)
    (hL : Lower L L 0) {c : ℝ} (hd : Rayleigh ((grow F (n+n)).strip R R) (2*c)) :
    Rayleigh ((grow F n).strip L R) c :=
  Slab.reflect _ _ _ (grow_core F) (grow_port F) L R hL hd

end SquareBand.Film
