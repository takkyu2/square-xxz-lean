module

public import XXZ.TideBound

/-!
# Signed temporal increment across one directed transition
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

structure Hop (ho : 2 ∣ L+3) (z w : Mark L N) (v : V) : Prop where
  loc : shift z v = w
  small : ∀ d, |v d| ≤ 1
  clock : 2*v none = Crown.sign ho z.2 + Crown.sign ho w.2

def Can (ho : 2 ∣ L+3) (z w : Mark L N) := ∃ v, Hop ho z w v

def axis (d : Ice.Dir) (a : ℤ) : V := fun e => if e=d then a else 0

theorem axis_small (d : Ice.Dir) (b : ℤ) (h : |b| ≤ 1) : ∀ e, |axis d b e| ≤ 1 := by
  intro e
  unfold axis
  split
  · exact h
  norm_num

theorem straight (ho : 2 ∣ L+3) (i : Fin N) (x : Site L) :
    Can ho (Coil.enter ho i x) (Coil.leave ho i x) := by
  unfold Coil.enter Coil.leave
  by_cases hh : shade ho x = 0
  · refine ⟨axis none 1,?_,axis_small _ _ (by norm_num),?_⟩
    · simp [shift,axis,slide,hh]; exact Prod.ext (add_zero _) (add_zero _)
    simp [Crown.sign,hh,axis]
  refine ⟨axis none (-1),?_,axis_small _ _ (by norm_num),?_⟩
  · simp [shift,axis,slide,hh]; exact Prod.ext (add_zero _) (add_zero _)
  simp [Crown.sign,hh,axis]

end XY.Square.Tide
