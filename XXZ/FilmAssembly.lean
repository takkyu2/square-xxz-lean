module

public import XXZ.FilmInterior
public import XXZ.FilmRim
public import XXZ.FilmSplit
public import XXZ.FilmControl

/-!
# Grouping the full strip as a sum of local windows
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


theorem assemble (m w : ℕ) [NeZero w] (z : Fin n) {j : Weights} (hj : ∀ a, 0 ≤ j a)
    (K A : Data n) (b : Bool) :
    (∑ i : Slots m, term w z j K A b i) =
      endTerm (grow (line j m) w) (cap m z j K A b) b := by
  simp only [endTerm,cap,map_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [grow,line,map_smul,root,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt (hj _),term,smul_sub,sideSpin]

def test (w m : ℕ) [NeZero w] (z : Fin n) (j : Weights) (K A : Data n) : Mat (Board w m) :=
  Strip.issue m (fun _ => interior w j) + Strip.issue m (fun _ => neighbor w j) +
    Strip.issue m (rim w z j K A)

theorem test_strip (m w : ℕ) [NeZero w] (z : Fin n) {j : Weights} (hj : ∀ a, 0 ≤ j a)
    (K A : Data n) :
    move (stack w m) (test w m z j K A) =
      (grow (line j m) w).strip (cap m z j K A false) (cap m z j K A true) := by
  rw [test,map_add,physical w m hj,set_rim,split_strip _ (cap m z j K A)]
  exact congrArg _ (sum_congr rfl fun b _ => assemble m w z hj K A b)

end SquareBand.Film
