module

public import XXZ.ColorBernstein

/-!
# Applying the transition matrix to the full list of spin labels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ} {h : ℕ}

def dot6 (p r : ℕ → ℤ) : ℤ :=
  Int.add (Int.add (Int.mul (p 0) (r 0)) (Int.mul (p 1) (r 1)))
    (Int.add (Int.add (Int.mul (p 2) (r 2)) (Int.mul (p 3) (r 3)))
      (Int.add (Int.mul (p 4) (r 4)) (Int.mul (p 5) (r 5))))

theorem dot6_eq (p r : ℕ → ℤ) : (dot6 p r:ℝ) =
    ∑ h ∈ range 6, (p h:ℝ)*r h := by
  change (((p 0*r 0+p 1*r 1 + ((p 2*r 2+p 3*r 3)+(p 4*r 4+p 5*r 5)):ℤ)):ℝ) = _
  norm_num [sum_range_succ]
  ring

def powerRow (i j : ℤ) (G : Sheet) (k h : ℕ) :=
  dot6 (transform i j k) (G h)

theorem powerRow_eq (G : Sheet) (i j : ℤ) (h : ℕ) (he : x+y=1) :
    evaluate 5 x y (fun k => (powerRow i j G k h:ℝ)) =
      (bank:ℝ) * polynomial G h (x*unit i+y*unit j) := by
  simp only [evaluate,powerRow,dot6_eq,mul_sum]
  rw [sum_comm,polynomial,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp_rw [← mul_assoc,← sum_mul]
  rw [← evaluate,power i j he (mem_range.mp hd)]
  ring

def allot (D : Index) (w : World) (f : ℕ → ℤ) :=
  ∑ n ∈ range 34560, (f n:ℝ) * face D w (idOf n)

theorem collection (G : Sheet) (i j : ℤ) (D w) (he : x+y=1) :
    evaluate 5 x y (fun k => allot D w (powerRow i j G k)) =
      (bank:ℝ) * money D w G (x*unit i+y*unit j) := by
  simp only [evaluate,allot,mul_sum]
  rw [sum_comm,money,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [← mul_assoc,← sum_mul]
  rw [← evaluate,powerRow_eq G i j n he]

def balance (D : Index) (w : World) (i j u v : ℤ) (G : Sheet) (k : ℕ) :=
  (affine u v k:ℝ) + allot D w (powerRow i j G k)

theorem balance_eq (G : Sheet) (i j u v : ℤ) (D w) (he : x+y=1) :
    evaluate 5 x y (balance D w i j u v G) =
      (bank:ℝ) * (x*(u:ℝ)+y*(v:ℝ)+money D w G (x*unit i+y*unit j)) := by
  rw [mul_add (bank:ℝ),← collection _ _ _ _ _ he,← shifted _ _ he]
  simp only [evaluate,balance,mul_add,sum_add_distrib]

end Curves

end XY.Square.Dots.Prism
