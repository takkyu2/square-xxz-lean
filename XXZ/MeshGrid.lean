module

public import Mathlib

/-!
# Integer square grids, a counting bound and a distant point
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

abbrev Grid (N : ℕ) := Fin N × Fin N

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

def steps (i j : Grid N) :=
  max (Nat.dist i.1.val j.1.val) (Nat.dist i.2.val j.2.val)

def width (i j : Grid N) := (steps i j : ℝ)

theorem symmetric (i j : Grid N) : width i j = width j i := by
  simp only [width,steps,Nat.dist]
  congr 1
  omega

theorem self (i : Grid N) : width i i = 0 := by simp [width,steps,Nat.dist]

theorem nonneg (i j : Grid N) : 0 ≤ width i j := Nat.cast_nonneg _

theorem axis_triangle (a b c : ℕ) : Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  unfold Nat.dist
  omega

theorem triangle (i j z : Grid N) : width i z ≤ width i j + width j z := by
  have hh : steps i z ≤ steps i j + steps j z := by
    unfold steps
    exact max_le ((axis_triangle _ j.1.val _).trans
      (Nat.add_le_add (le_max_left ..) (le_max_left ..)))
      ((axis_triangle _ j.2.val _).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..)))
  unfold width
  exact_mod_cast hh

def neighbors (i : Grid N) (r : ℕ) := univ.filter fun z => steps i z < r

theorem count (i : Grid N) (r : ℕ) : (neighbors i r).card ≤ 4*r^2 := by
  let f := fun z : Grid N => (z.1.val + r - i.1.val, z.2.val + r - i.2.val)
  have hm (z : Grid N) : z ∈ (neighbors i r : Set (Grid N)) ↔ steps i z < r := by
    simp [neighbors]
  have hu : (neighbors i r).card ≤ ((range (2*r)) ×ˢ (range (2*r))).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      rw [hm] at hz
      simp only [f,mem_coe,mem_product,mem_range]
      unfold steps Nat.dist at hz
      omega
    intro z hz w hw he
    rw [hm] at hz hw
    simp only [steps,Nat.dist] at hz hw
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa only [card_product,card_range,show 2*r*(2*r) = 4*r^2 by ring] using hu

theorem distant (h : 2*r+1 ≤ N) (i : Grid N) : ∃ j, r ≤ steps i j := by
  by_cases hi : r ≤ i.1.val
  · exact ⟨(⟨0,by omega⟩,i.2),by simp only [steps,Nat.dist]; omega⟩
  exact ⟨(⟨2*r,by omega⟩,i.2),by simp only [steps,Nat.dist]; omega⟩

end XY.Square.Mesh
