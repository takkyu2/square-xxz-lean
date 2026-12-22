module

public import XXZ.RibbonTop

/-!
# Control of a normalized insertion by its value at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def disk := ball (0:ℂ) 1
def small := ball (0:ℂ) (1/2)

theorem small_open : IsOpen small := isOpen_ball
theorem small_zero : 0 ∈ small := mem_ball_self (by norm_num)
theorem small_disk (h : z ∈ small) : z ∈ disk :=
  ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) h
theorem disk_zero : 0 ∈ disk := mem_ball_self one_pos

theorem schwarz (hd : DifferentiableOn ℂ F disk) (hp : ∀ z ∈ disk, F z ∈ right)
    (hz : z ∈ small) : ‖F z‖ ≤ 3 * ‖F 0‖ := by
  let g := fun u => Pin.relative (F u) (F 0)
  have h₀ : g 0 = 0 := by simp [g,Pin.relative]
  have hg : DifferentiableOn ℂ g disk :=
    (hd.sub_const _).div (hd.add_const _) (fun u hu => plus_ne (hp _ hu) (hp _ disk_zero))
  have hs : Set.MapsTo g disk (closedBall (g 0) 1) := by
    rw [h₀]
    exact fun _ hu => ball_subset_closedBall (relative_mem (hp _ hu) (hp _ disk_zero))
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hs (small_disk hz)
  rw [h₀,dist_zero_right,dist_zero_right,div_one,one_mul] at he
  have hh : ‖g z‖ ≤ 1/2 := he.trans (by simpa [small] using (mem_ball.mp hz).le)
  unfold g Pin.relative at hh
  rw [norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (plus_ne (hp _ (small_disk hz)) (hp _ disk_zero)))] at hh
  linarith only [hh,norm_sub_norm_le (F z) (F 0),norm_add_le (F z) (conj (F 0)),
    Complex.norm_conj (F 0)]

theorem affine_ratio {p q : ℂ} (h : ∀ z : ℂ, 0 ≤ z.re → p + z*q ≠ 0) :
    (p+q)/p ∈ right := by
  have hp : p ≠ 0 := by simpa using h 0 (by simp)
  have hh : 0 ≤ (q/p).re := by
    by_contra! ht
    have hq : q ≠ 0 := by intro e; simp [e] at ht
    have hu : 0 ≤ (-(p/q)).re := by
      rw [← inv_div,Complex.neg_re,Complex.inv_re]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ht.le (Complex.normSq_nonneg _))
    exact h _ hu (by rw [neg_mul,div_mul_cancel₀ _ hq,add_neg_cancel])
  rw [add_div,div_self hp]
  change 0 < (1+q/p).re
  rw [Complex.add_re,Complex.one_re]
  linarith

end XY.Square.Response
