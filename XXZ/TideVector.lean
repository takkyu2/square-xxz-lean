module

public import XXZ.TideNear

/-!
# The metric with n temporal ticks per spatial step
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

abbrev V := Ice.Dir → ℤ

def rate (n : ℕ) : Ice.Dir → ℕ
  | none => n
  | some _ => 1

def normBound (n B : ℕ) (d : Ice.Dir) : ℤ := (rate n d:ℤ)*B

def box (n B : ℕ) (x : V) : Prop := ∀ d, |x d| ≤ normBound n B d

def hits (n B : ℕ) (x : V) : Prop := ∃ d, normBound n B d ≤ |x d|

def shift (z : Mark L N) (v : V) : Mark L N :=
  (slide z.1 (v none),slide z.2.1 (v (some false)),slide z.2.2 (v (some true)))

theorem shift_zero (z : Mark L N) : shift z 0 = z := by
  exact Prod.ext (slide_zero _) (Prod.ext (slide_zero _) (slide_zero _))

theorem shift_add (z : Mark L N) (x y : V) : shift (shift z x) y = shift z (x+y) := by
  exact Prod.ext (slide_add _ _ _) (Prod.ext (slide_add _ _ _) (slide_add _ _ _))

theorem close_bound (hp : Sleet.Fits p n B) {v : V} (hb : box n B v) (z : Mark L N) :
    Region.Close p (loc p z) (loc p (shift z v)) := by
  refine ⟨near_shift p.t (x:=z.1) (a:=v none) rfl ?_,
    near_shift p.x (x:=z.2.1) (a:=v (some false)) rfl ?_,
    near_shift p.y (x:=z.2.2) (a:=v (some true)) rfl ?_⟩
  · simpa [hp.time,normBound,rate] using hb none
  · simpa [hp.x,normBound,rate] using hb (some false)
  simpa [hp.y,normBound,rate] using hb (some true)

end XY.Square.Tide
