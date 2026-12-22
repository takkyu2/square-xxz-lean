module

public import XXZ.MeshGrid

/-!
# Rectangular means and exact boundary differences
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

def avg (n : ℕ) (u : ℕ → ℝ) := (∑ i ∈ range n, u i) / n

theorem avg_sub (n : ℕ) (u v : ℕ → ℝ) :
    avg n u - avg n v = avg n (fun i => u i - v i) := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem le_avg (hn : 0 < n) {u : ℕ → ℝ} (h : ∀ i < n, c ≤ u i) :
    c ≤ avg n u := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [avg,le_div_iff₀ hp,mul_comm,← nsmul_eq_mul]
  simpa only [sum_const,card_range] using
    (sum_le_sum (s:=range n) fun i hi => h i (mem_range.mp hi))

theorem avg_abs (hn : 0 < n) {u : ℕ → ℝ} (h : ∀ i < n, |u i| ≤ c) :
    |avg n u| ≤ c := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [avg,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s:=range n) fun i hi => h i (mem_range.mp hi))

def box (n m : ℕ) (f : ℤ → ℤ → ℝ) (x y : ℤ) :=
  avg n fun i => avg m fun j => f (x+i) (y+j)

def evenBox (n m : ℕ) (f : ℤ → ℤ → ℝ) (x y : ℤ) :=
  (box n m f x y + box n m f x (-y))/2

theorem transpose (n m : ℕ) (f : ℤ → ℤ → ℝ) (x y : ℤ) :
    box n m f x y = box m n (fun s t => f t s) y x := by
  simp only [box,avg,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem horizontal (hn : 0 < n) (m : ℕ) (f : ℤ → ℤ → ℝ) (x y : ℤ) :
    n * (box n m f (x+1) y - box n m f x y) =
      avg m fun j => f (x+n) (y+j) - f x (y+j) := by
  let u := fun i : ℕ => avg m fun j => f (x+i) (y+j)
  have hh : box n m f (x+1) y = avg n (fun i => u (i+1)) := by
    simp only [box,u,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℤ)]
  rw [hh,show box n m f x y = avg n u from rfl,avg_sub,avg,sum_range_sub u,
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
  simp only [u,Nat.cast_zero,add_zero,avg_sub]

theorem vertical (n : ℕ) (hm : 0 < m) (f : ℤ → ℤ → ℝ) (x y : ℤ) :
    m * (box n m f x (y+1) - box n m f x y) =
      avg n fun i => f (x+i) (y+m) - f (x+i) y := by
  rw [transpose,transpose n m f x y,horizontal hm]

end XY.Square.Mesh
