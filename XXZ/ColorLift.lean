module

public import XXZ.ColorPower

/-!
# One step of degree elevation when the weights of both tests vary linearly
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

def via (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then f 0 else if k = 6 then g 5 else f k + g (k-1)

theorem degree_six (f g : ℕ → ℝ) (x y : ℝ) :
    evaluate 6 x y (via f g) = x*evaluate 5 x y f + y*evaluate 5 x y g := by
  norm_num [evaluate,monomial,sum_range_succ,via]
  ring

theorem positive (f : ℕ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : ∀ k < 7, 0 ≤ f k) : 0 ≤ evaluate 6 x y f := by
  refine sum_nonneg fun k hk => mul_nonneg ?_ (hf k (mem_range.mp hk))
  unfold monomial
  positivity

structure Edge where
  i : ℤ
  j : ℤ
  start : Signal
  stop : Signal
  left : ℤ
  left' : ℤ
  right : ℤ
  right' : ℤ

namespace Edge

variable (B : Edge)

def scalar (k : ℕ) : ℤ :=
  if k=0 then affine B.left B.left' 0
  else if k=6 then affine B.right B.right' 5
  else Int.add (affine B.left B.left' k) (affine B.right B.right' (Nat.sub k 1))

def row (k : ℕ) : ℕ → ℤ :=
  if k=0 then powerRow B.i B.j B.start.cells 0
  else if k=6 then powerRow B.i B.j B.stop.cells 5
  else fun n => Int.add (powerRow B.i B.j B.start.cells k n)
    (powerRow B.i B.j B.stop.cells (Nat.sub k 1) n)

def account (D : Index) (w : World) (k : ℕ) := (B.scalar k:ℝ) + allot D w (B.row k)

theorem separated (D w) : B.account D w =
    via (balance D w B.i B.j B.left B.left' B.start.cells)
      (balance D w B.i B.j B.right B.right' B.stop.cells) := by
  funext k
  unfold account scalar row via balance
  split
  · rfl
  split
  · rfl
  simp only [allot,show ∀ a b : ℤ, Int.add a b = a + b from fun _ _ => rfl,
    Int.cast_add,add_mul,sum_add_distrib,Nat.sub_eq]
  ring

end Edge

end Curves

end XY.Square.Dots.Prism
