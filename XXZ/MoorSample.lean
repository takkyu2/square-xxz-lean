module

public import XXZ.MoorSite

/-!
# Finding the second strand on the sampled time slice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] {h : p.t.width=z*H} {w : Fin z} {x : Site L} {e : Edge L}

def first (h : p.t.width=z*H) (w : Fin z) := slot h (w,0)

def shallow (h : p.t.width=z*H) (a : ℝ) :=
  Kite.oddity p (Kite.slices p (first h)) a

theorem side (hp : Sleet.Fits p M.n B) (hh : 100*M.e < M.m)
    (he : 3 < M.e*B^2) (hr : 0 < M.e)
    {r : Component u} (hs : M.m-19*M.e ≤ Kite.share p u r j)
    (ha : ¬shallow h M.e j u) (w : Fin z) (e : Edge L) (x : Site L) :
    ∃ y ∈ ground p j, ¬Walls.incident e y ∧ y ≠ x ∧ node u (beat h j w 0) y = r := by
  have hx := Kite.slices_good r j (timesAt:=first h) ha w
  have ht : M.e ≤ Kite.slice p u r j (first h w) := by linarith
  exact outside hp j (first h w)
    (he.trans_le (mul_le_mul_of_nonneg_right ht (by positivity))) e x

end XY.Square.Moor
