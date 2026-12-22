module

public import XXZ.LoomJoin

/-!
# Bilinear trace and its dyadic denominator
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

set_option exponentiation.threshold 1024

def inner (a : ℕ) (x y : Rows) :=
  diagSum (a+346) (mult 19 a 338 (a+346) x y)

theorem inner_ok {A B : RM 19} (ha : space a 338 (a+346))
    (hx : Packs a d x A) (hy : Packs 338 243 y B) :
    trace (A*B) = ((2:ℝ)^(d+243))⁻¹ * inner a x y := by
  rw [hx.2,hy.2,packReal_mul,packReal_trace,inner,diagSum_eq,
    (mult_ok ha (by decide) hx.1 hy.1).2]

variable (h : ∀ i : Site, p.Suitable i)

def W (k : ℕ) (l : Wing ℤ) := curtain (p.bundle h) p.display k l

def WF (k : ℕ) (l : Wing ℤ) :=
  bounce (p.bundle h) p.display k l.2.2
    (middle (p.bundle h) p.display k l.1 l.2.1)

theorem WF_eq (k : ℕ) (l : Wing ℤ) : p.WF h k l = p.W h k l := by
  funext i j
  exact (curtain_eq ..).symm

def sent (a k : ℕ) (u : ℤ) (X Y : ℕ → Rows) :=
  addUp 89 fun i =>
    if p.flag i k == u then inner a (X i) (Y i) else 0

theorem sent_ok {X Y : ℕ → Rows} {A B : Site → RM 19} (k : ℕ) (u : ℤ)
    (ha : space a 338 (a+346))
    (hx : ∀ i : Site, p.display i k = u → Packs a d (X i) (A i))
    (hy : ∀ i : Site, p.display i k = u → Packs 338 243 (Y i) (B i)) :
    (∑ x : Letter p.display k u, trace (A x * B x)) =
      ((2:ℝ)^(d+243))⁻¹ * p.sent a k u X Y := by
  rw [letter_sum p.display k (fun x => trace (A x * B x)) u,
    sent,addUp_eq,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh : p.flag i k = p.display i k := rfl
  simp only [beq_iff_eq,hh]
  split
  · rename_i hi
    exact inner_ok ha (hx i hi) (hy i hi)
  simp

theorem vertical_mass {l r : Wing ℤ} {X Y : Double}
    (hx : Diag 243 338 X (p.WF h k l)) (hy : Diag 243 338 Y (p.WF h k r)) (u : ℤ) :
    massV (p.bundle h) p.display k l r u =
      ((2:ℝ)^486)⁻¹ * p.sent 338 k u X.signed Y.plain := by
  rw [p.WF_eq] at hx hy
  rw [massV_proj]
  exact p.sent_ok (A:=fun i => dress (p.bundle h) (p.W h k l i i))
    (B:=fun i => p.W h k r i i) k u (d:=243) (a:=338) (by decide)
    (fun i _ => hx.turn i) (fun i _ => hy.main i)

end Board

end XY.Square.Weld.Loom
