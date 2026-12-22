module

public import XXZ.DikePadding

/-!
# Coupled offsets for smoothing the corner values
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

abbrev Pulse (n r : ℕ) := Fin r × Fin n

def clock (j : Pulse n r) := (finProdFinEquiv j).val+1
def row (j : Pulse n r) := 2*(j.1.val+1)

theorem clock_inj : Function.Injective (clock (n:=n) (r:=r)) := by
  intro j k h
  exact finProdFinEquiv.injective (Fin.ext (Nat.succ.inj h))

theorem row_inj (j k : Pulse n r) (he : row j = row k) : j.1 = k.1 := by
  unfold row at he
  exact Fin.ext (by omega)

theorem clock_lt (j : Pulse n r) : clock j < n*(8*r) := by
  have := (finProdFinEquiv j).isLt
  rw [show n*(8*r) = 8*(r*n) by ring]
  unfold clock; omega

theorem row_lt (j : Pulse n r) : row j < 8*r := by
  unfold row
  have := j.1.isLt
  omega

def point (p : Layout L N) (j : Pulse n r) (z : Mark L N) :=
  loc p (z + Sleet.offset L N (clock j) (row j) (row j))

theorem corner_at (hp : Sleet.Fits p n (8*r)) (j : Pulse n r) (h : Nearby z z') :
    Corner p (loc p z) (point p j z') := by
  exact safe h (Nat.succ_pos _) (hp.time.symm ▸ clock_lt j)
    (show 0 < row j by unfold row; omega) (hp.x.symm ▸ row_lt j) (hp.y.symm ▸ row_lt j)

end XY.Square.Dike
