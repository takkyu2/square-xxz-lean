module

public import XXZ.LoomSplit

/-!
# Certified weighted column products for the quadratic penalty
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

open Contraction
open SquareBand.Gram

namespace Bid

variable {s : Bid n} {i j : ℕ}

def score (s : Bid n) (i : ℕ) := addUp n fun j =>
  Int.mul (s.gram i j) (level s.H i j)

def scoreTest (s : Bid n) (w : ℕ → ℤ) (i : ℕ) := s.score i == w i

variable (h : s.Fits)
include h

theorem part_bound (i : ℕ) : |s.part i| ≤ 2^34 := by
  have aux (k : ℕ) (hk : k ≤ 131072) : |(k:ℤ)^2| ≤ 2^34 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have ht : (k:ℤ) ≤ 131072 := by exact_mod_cast hk
    nlinarith
  unfold part
  split <;> apply aux <;> unfold Fits at h <;> omega

theorem gram_eq (i j : ℕ) :
    s.gram i j = ∑ k : Fin n, s.Jn k i * (s.part k * s.Jn k j) := by
  rw [gram,front_eq h,back_eq h]
  refine dot_result Fin.isLt Fin.val_injective h.1 (by decide)
    (a:=2^26) (b:=2^34*2^26) (by decide) (by decide) ?_ ?_ ?_
  · rw [Fintype.card_fin]
    have hn : (n:ℤ) ≤ 1500 := by exact_mod_cast h.2.1
    have hw : (n:ℤ)*(n*(2^26*(2^34*2^26))) ≤ 1500*(1500*(2^26*(2^34*2^26))) := by
      gcongr
    exact hw.trans_lt (by decide)
  · exact fun k => scalar_bound (by decide : 0 < 27) _ _
  intro k
  rw [abs_mul]
  exact mul_le_mul (part_bound h k) (scalar_bound (by decide : 0 < 27) _ _)
    (abs_nonneg _) (by decide)

end Bid

end Board

end XY.Square.Weld.Loom
