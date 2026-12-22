module

public import XXZ.FilmTape

/-!
# Exact initial environments at denominator two to the eighty-fourth
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


def inlet (r : ℕ) (p : Rows) := diagonalInput 96 r (p.map (· <<< 24))

def outlet (r : ℕ) := diagonalInput 96 r (List.replicate r (1 <<< 84))

theorem lone (i : Fin 1) (r : ℕ) (p : Rows) : plane r 1 96 p i = matrix r r 96 p := by
  ext j k; simp [plane,matrix]

theorem seed_in (h : Strip.Test.level r ((2^30)^2) p = true) :
    Seed true (diagonal (Strip.prob r (↑((2^30)^2:ℕ)) p)) (inlet r p) := by
  have hp (i : Fin r) : i.val < p.length := (Strip.Test.level_eq h).1.symm ▸ i.isLt
  have hb (i : Fin r) : (p.map (· <<< 24))[i.val]?.getD 0 < offset 96 := by
    have hh := Strip.Test.level_bound h i
    simp [hp,offset,Nat.shiftLeft_eq] at hh ⊢
    omega
  refine ⟨by simp [inlet,diagonalInput],Prices.diag (fun i => by unfold Strip.prob; positivity)
    (Strip.Test.level_unit (by decide) h),fun a => ?_⟩
  rw [environment,lone,inlet,diagonal_entry (by decide) hb]
  ext i j
  by_cases he : i = j
  · subst j
    norm_num [Strip.overReal,weights,Strip.prob,hp,Nat.shiftLeft_eq]
    ring
  simp [Strip.overReal,weights,he]

theorem seed_out (r : ℕ) : Seed false (1 : Mat (Fin r)) (outlet r) := by
  have hb (i : Fin r) : (List.replicate r (1 <<< 84 : ℕ))[i.val]?.getD 0 < offset 96 := by
    simp [offset]
  refine ⟨by simp [outlet,diagonalInput],Tests.eye,fun a => ?_⟩
  rw [environment,lone,outlet,diagonal_entry (by decide) hb]
  ext i j
  by_cases he : i = j
  · subst j
    norm_num [Strip.overReal,weights,Nat.shiftLeft_eq]
  simp [Strip.overReal,weights,he]

end SquareBand.Film
