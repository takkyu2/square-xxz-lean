module

public import XXZ.FilmAssembly

/-!
# Uniform operator bounds on the physical and boundary insertions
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
variable {w : ℕ}

theorem undo (e : X ≃ Y) {A : Mat X} {u : ℝ} (h : NormBound (move e A) u) : NormBound A u := by
  have ht := norm_move e.symm h
  have he : move e.symm (move e A) = A := by
    ext
    rw [move_apply,move_apply,Equiv.symm_symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rwa [he] at ht

theorem dot_bound (p : Fin m) (h : Fin w) (a : Axis) :
    NormBound (dot p h a) 1 := by
  apply undo (stack _ _)
  rw [stack_dot,midGrid,AlgHom.comp_apply,onLeft_eq,onRight_eq]
  exact ((atOne_bound (atOne_bound (letter_norm a) p) h).left _).right _

theorem outside_bound {A : Mat (Row n)} {u : ℝ} (h : NormBound A u) (w : ℕ) (b : Bool) :
    NormBound (outside w b A) u := by
  apply undo (stack _ _)
  rw [stack_rail,extremity]
  split
  · rw [AlgHom.comp_apply,onRight_eq,onRight_eq]
    exact (h.right _).right _
  rw [onLeft_eq]
  exact h.left _

theorem outside_sub (w : ℕ) (b : Bool) (A B : Mat (Row n)) :
    outside w b (A-B) = outside w b A - outside w b B := by
  apply (move (stack _ _)).injective
  rw [map_sub,stack_rail,stack_rail,stack_rail,map_sub]

def actual (w : ℕ) [NeZero w] (z : Fin n) (b : Bool) (a : Axis)
    (D A : Mat (Row n)) : Mat (Board w n) :=
  outside w b D - dot z (tip w b) a * outside w b A

def tol : ℝ := 1 / 10^12

structure TestedAt (D A E : Mat (Row n)) : Prop where
  certified : Certified D A
  error : NormBound (D-E) tol

theorem actual_change {D A E : Mat (Row n)} (h : TestedAt D A E)
    (w : ℕ) [NeZero w] (z : Fin n) (b : Bool) (a : Axis) :
    NormBound (actual w z b a D A - actual w z b a E A) tol := by
  rw [actual,actual,sub_sub_sub_cancel_right,← outside_sub]
  exact outside_bound h.error _ _

theorem actual_upper {D A E : Mat (Row n)} (h : TestedAt D A E)
    (w : ℕ) [NeZero w] (z : Fin n) (b : Bool) (a : Axis) :
    Rayleigh (-actual w z b a E A) (-68) := by
  have hd := outside_bound h.certified.sizeK w b
  have ha := (dot_bound z (tip w b) a).mul (outside_bound h.certified.sizeA w b)
  have he := actual_change h w z b a
  have hh := (hd.upper.add ha.lower).add he.lower
  rw [show -outside w b D + dot z (tip w b) a * outside w b A +
      (actual w z b a D A - actual w z b a E A) = -actual w z b a E A by
    unfold actual; abel] at hh
  exact hh.mono (by norm_num [tol])

end SquareBand.Film
