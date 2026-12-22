module

public import XXZ.MeshMean

/-!
# From two scales of oscillation control to a unidirectional slope
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

structure Slope (n N : ℕ) (c : ℝ) (g : ℕ → ℕ → ℝ) : Prop where
  along : ∀ x y : ℕ, x < N → y < N → c/4 ≤ n * (g (x+1) y - g x y)
  across : ∀ x y : ℕ, x < N → y < N → n * |g x (y+1) - g x y| ≤ c/8

def field (n m : ℕ) (f : ℤ → ℤ → ℝ) := fun x y : ℕ => evenBox n m f x y

theorem across_estimate (hn : 0 < n) (hm : 0 < m) (f : ℤ → ℤ → ℝ)
    (hu : ∀ x y z : ℤ, |y-z| ≤ 2*(N:ℤ) → |f x y - f x z| ≤ b)
    (x y : ℕ) (hy : y < N) :
    m * |field n m f x (y+1) - field n m f x y| ≤ b := by
  let u := (y:ℤ)
  let v := -u-1
  have hd : |u-v| ≤ 2*(N:ℤ) := by unfold v u; rw [abs_le]; omega
  let G := fun s => box n m f x s
  have he : field n m f x (y+1) - field n m f x y =
      ((G (u+1)-G u) - (G (v+1)-G v))/2 := by
    simp only [field,evenBox,G,v,u,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg]
    ring_nf
  have hl : |m * (G (u+1)-G u) - m * (G (v+1)-G v)| ≤ 2*b := by
    unfold G
    rw [vertical n hm,vertical n hm,avg_sub]
    apply avg_abs hn
    intro i _
    rw [sub_sub_sub_comm]
    apply (abs_sub ..).trans
    have hh := hu (x+i) (u+m) (v+m) (by rwa [add_sub_add_right_eq_sub])
    linarith only [hh,hu (x+i) u v hd]
  rw [he,abs_div,← mul_div_assoc,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),
    ← abs_mul,mul_sub]
  norm_num
  linarith only [hl]

theorem slope_of (hn : 0 < n) (hm : 0 < m) (f : ℤ → ℤ → ℝ)
    (hb : (n:ℝ)*b ≤ m*(c/8))
    (hl : ∀ x y : ℤ, |x| ≤ (N:ℤ) → |y| ≤ (N:ℤ)+m → c/4 ≤ f (x+n) y - f x y)
    (hu : ∀ x y z : ℤ, |y-z| ≤ 2*(N:ℤ) → |f x y - f x z| ≤ b) :
    Slope n N c (field n m f) := by
  constructor
  · intro x y hx hy
    have hh (z : ℤ) (hz : |z| ≤ (N:ℤ)) :
        c/4 ≤ n * (box n m f (x+1) z - box n m f x z) := by
      rw [horizontal hn]
      rw [abs_le] at hz
      exact le_avg hm fun j hj => hl _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have hp := hh y (by rw [abs_le]; omega)
    have hq := hh (-y) (by rw [abs_le]; omega)
    simp only [field,evenBox,Nat.cast_add,Nat.cast_one]
    linarith only [hp,hq]
  intro x y _ hy
  have hh := across_estimate hn hm f hu x y hy
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]

end XY.Square.Mesh
