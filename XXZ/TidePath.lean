module

public import XXZ.TideLift

/-!
# The lifted path and its subintervals
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) (i j : ℕ)

def visit := (Coil.forward ho u ^ i) z

def drift := ∑ l ∈ range i, vector ho u (visit ho u z l)

theorem visit_zero : visit ho u z 0 = z := rfl
theorem visit_succ : visit ho u z (i+1) = Coil.forward ho u (visit ho u z i) := by
  rw [visit,pow_succ']; rfl

theorem visit_add : visit ho u z (i+j) = visit ho u (visit ho u z i) j := by
  rw [visit,add_comm i,pow_add];rfl

theorem visit_loop : loopAt u (visit ho u z i) = loopAt u z :=
  (Coil.loop_steps ho u z i).symm

theorem drift_zero : drift ho u z 0 = 0 := by simp [drift]

theorem drift_succ : drift ho u z (i+1) =
    drift ho u z i + vector ho u (visit ho u z i) := by
  rw [drift,sum_range_succ];rfl

theorem drift_add : drift ho u z (i+j) =
    drift ho u z i + drift ho u (visit ho u z i) j := by
  simp only [drift,sum_range_add,visit_add ho u z i]

theorem shifted : shift z (drift ho u z i) = visit ho u z i := by
  induction i with
  | zero => rw [drift_zero,shift_zero,visit_zero]
  | succ i ih =>
    rw [drift_succ,← shift_add,ih,visit_succ]
    exact (hop ..).loc

theorem drift_sub (h : i ≤ j) :
    drift ho u (visit ho u z i) (j-i) = drift ho u z j - drift ho u z i := by
  rw [eq_sub_iff_add_eq',← drift_add,Nat.add_sub_of_le h]

end XY.Square.Tide
