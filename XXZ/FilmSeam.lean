module

public import XXZ.FilmSquare

/-!
# The two rows of closing bonds cost only a perimeter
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


omit [DecidableEq X] in
theorem scale {A : Mat X} {c d : ℝ} (h : Rayleigh A d) (hc : 0 ≤ c) :
    Rayleigh (c • A) (c*d) := by
  intro u
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) hc

omit [DecidableEq X] in
theorem rows_bound {f : Fin n → Mat X} {c : ℝ} (h : ∀ i, Rayleigh (f i) (-c)) :
    Rayleigh (∑ i, f i) (-(n*c)) := by
  simpa using Rayleigh.sum univ f (fun _ => -c) (fun i _ => h i)

theorem edge_bound {j : Weights} (hj : ∀ a, 0 ≤ j a) (p q : Fin m) (h l : Fin n) :
    Rayleigh (edge j p q h l) (-(∑ a, j a)) := by
  rw [edge,← Finset.sum_neg_distrib]
  apply Rayleigh.sum
  intro a _
  have hm := (atOne_bound (atOne_bound (letter_norm a) p) h).mul
    (atOne_bound (atOne_bound (letter_norm a) q) l)
  simpa [sideSpin] using scale hm.lower (hj a)

def next [NeZero n] (i : Fin n) : Fin n := i+1

theorem next_to (i : Span (n+1)) : next (fromIx i) = toIx i := by
  have hi : i.val < n := i.isLt
  apply Fin.ext
  rw [next,Fin.val_add,Fin.val_one']
  simp only [fromIx,toIx,Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem sum_next {M : Type} [AddCommMonoid M] (f : Fin (n+1) → Fin (n+1) → M) :
    ∑ i, f i (next i) = (∑ i : Span (n+1), f (fromIx i) (toIx i)) +
      f (lastIx (n+1)) 0 := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg (f (fromIx i)) (next_to i)
  · have hl : next (Fin.last n) = 0 := by simp [next]
    rw [hl]
    rfl

def closed (j : Weights) (n : ℕ) [NeZero n] : Mat (Grid n n) :=
  -((∑ h : Fin n, ∑ p : Fin n, edge j p (next p) h h) +
    ∑ i : Fin n, ∑ p : Fin n, edge j p p i (next i))

theorem cut_square {j : Weights} (hj : ∀ a, 0 ≤ j a) {u : ℝ}
    (hc : Rayleigh (closed j (n+1)) u) :
    Rayleigh (grow (line j (n+1)) (n+1)).core (u-2*(n+1 : ℕ)*(∑ a, j a)) := by
  let B := lastIx (n+1)
  have hh := rows_bound (fun h : Fin (n+1) => edge_bound hj B 0 h h)
  have hv := rows_bound (fun p : Fin (n+1) => edge_bound hj p p B 0)
  have h := (hc.add hh).add hv
  convert h using 1
  · rw [grow_edge hj,closed]
    simp_rw [fun h : Fin (n+1) => sum_next (n := n) (fun p q => edge j p q h h)]
    rw [sum_next (n := n) (fun i k => ∑ p : Fin (n+1), edge j p p i k),sum_add_distrib]
    unfold B
    abel
  · ring

end SquareBand.Film
