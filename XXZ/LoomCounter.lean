module

public import XXZ.LoomTrace

/-!
# Integer population statistics with half-weight outer rows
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

def flag (i k : ℕ) : ℤ := if p.marked i k then 1 else 0

def freq (i : ℕ) : ℤ :=
  2 * addUp 7 (fun k => p.flag i (1+k)) + p.flag i 0 + p.flag i 8

theorem cast_flag (i : Site) (k : ℕ) :
    (p.flag i k:ℝ) = occupied k (p.display i) := by
  cases h : p.marked i k <;> simp [flag,display,occupied,h]

theorem freq_eq (i : Site) :
    (p.freq i : ℝ) =
      2*(∑ k ∈ Ico 1 8, occupied k (p.display i)) +
        occupied 0 (p.display i) + occupied 8 (p.display i) := by
  rw [freq,addUp_eq,Fin.sum_univ_eq_sum_range (fun k => p.flag i (1+k)) 7,Finset.sum_Ico_eq_sum_range]
  push_cast
  simp only [cast_flag]

variable (h : ∀ i : Site, p.Suitable i)

theorem population_eq :
    (p.bundle h).population p.display 8 =
      (∑ i : Site, trace ((p.bundle h).L i * (p.bundle h).R i) * p.freq i) / 2 := by
  unfold Bundle.population Bundle.column
  rw [sum_comm]
  rw [sum_div,sum_div,sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [p.freq_eq,← mul_sum]
  ring

end Board

end XY.Square.Weld.Loom
