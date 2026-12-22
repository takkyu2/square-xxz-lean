module

public import XXZ.ShoalScore

/-!
# A potential at the entrance and exit of each vertical segment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (P : Fin N → Site L → ℝ)

def start (z : Mark L N) := if shade ho z.2 = 0 then P z.1 z.2 else P (z.1+1) z.2
def finish (z : Mark L N) := if shade ho z.2 = 0 then P (z.1+1) z.2 else P z.1 z.2

theorem start_leave (i : Fin N) (x : Site L) :
    start ho P (leave ho i x) = P (i+1) x := by
  by_cases h : shade ho x = 0 <;> simp [start,leave,h]

theorem finish_enter (i : Fin N) (x : Site L) :
    finish ho P (enter ho i x) = P (i+1) x := by
  by_cases h : shade ho x = 0 <;> simp [finish,enter,h]

def value (v : Film L N) (z : Mark L N) := Facet.val (v z.1 z.2)

theorem vertical (he : ∀ i x, δ * Q i x = P i x - P (i+1) x)
    (v : Film L N) :
    ∑ i, δ * Canal.dot ho (Q i) (v i) =
      ∑ z, value v z * (start ho P z - finish ho P z) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [time_change ho (he i),Canal.dot,Canal.dot,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : shade ho x = 0 <;>
    simp [Canal.current,Crown.sign,start,finish,h,value] <;> ring

end XY.Square.Shoal
