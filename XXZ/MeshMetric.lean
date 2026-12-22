module

public import XXZ.MeshSeparate

/-!
# Lower Lipschitz estimate for the two measured coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

theorem square_bound (hc : 0 < c) (h : c/8 * x ≤ (a*b) * |y|) (hx : 0 ≤ x) (z : ℝ) :
    x^2 ≤ (8*a/c*b)^2 * (y^2+z^2) := by
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow (_*b),sq_abs] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg z))
    (sq_nonneg (8*a/c*b)))
  field_simp
  linarith only [hh]

theorem Slope.metric {g : ℕ → ℕ → ℝ} (h : Slope (k*N) N c g) (hc : 0 < c)
    (i j : Grid N) :
    width i j ^ 2 ≤ (8*(k:ℝ)/c*N)^2 *
      ((g i.1 i.2 - g j.1 j.2)^2 + (g i.2 i.1 - g j.2 j.1)^2) := by
  rcases le_total (Nat.dist i.2.val j.2.val) (Nat.dist i.1.val j.1.val) with hd|hd
  · have hh := h.apart hc.le i j hd
    rw [Nat.cast_mul] at hh
    exact square_bound hc hh (nonneg ..) _
  have hh := h.apart hc.le i.swap j.swap hd
  rw [Nat.cast_mul,show width i.swap j.swap = width i j by
    simp only [width,steps,Prod.fst_swap,Prod.snd_swap,max_comm]] at hh
  rw [add_comm]
  exact square_bound hc hh (nonneg ..) _

end XY.Square.Mesh
