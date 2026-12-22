module

public import XXZ.RouteBoard

/-!
# Summability per occupied edge, with constants independent of the torus size
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset Jastrow

variable {L : ℕ} {a : ℝ}

def tailTerm (a : ℝ) (n : ℕ) := 128 / a^4 * (1 / ((n:ℝ)+1)^2)

def budget (a : ℝ) := ∑' n, tailTerm a n

theorem summable (a : ℝ) : Summable (tailTerm a) := by
  have h := (summable_nat_add_iff (f := fun n => 1 / (n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  unfold tailTerm
  simpa using h.mul_left (128/a^4)

theorem site_sum (ha : 0 < a) (hu : a ≤ 1) (x : Site L) :
    ∑ y : Site L, 32 / (1 + a*radius (x-y))^4 ≤ budget a := by
  let g (y : Site L) := radius (x-y)
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := g) (t := univ.image g)
    (fun i hi => mem_image_of_mem g hi)]
  refine le_trans ?_ ((summable a).sum_le_tsum (univ.image g)
    (fun i _ => by unfold tailTerm; positivity))
  apply sum_le_sum
  intro n _
  have hs : univ.filter (fun y => g y = n) ⊆ ball x (n+1) :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le (mem_filter.mp hy).2.le⟩
  have hn : ((univ.filter (fun y => g y = n)).card:ℝ) ≤ (2*((n:ℝ)+1))^2 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (by simpa using ball_card x (n+1))
  have he : ∑ y ∈ univ.filter (fun y => g y = n), 32 / (1+a*radius (x-y))^4 =
      ∑ _y ∈ univ.filter (fun y => g y = n), 32 / (1+a*n)^4 := by
    refine sum_congr rfl (fun y hy => ?_)
    rw [show radius (x-y) = n from (mem_filter.mp hy).2]
  rw [he,sum_const,nsmul_eq_mul,tailTerm]
  refine (mul_le_mul hn (div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < (a*((n:ℝ)+1))^4)
    (pow_le_pow_left₀ (by positivity) (by linarith : a*((n:ℝ)+1) ≤ 1+a*n) _))
    (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith

theorem edge_sum (ha : 0 < a) (hu : a ≤ 1) (e : Edge L) :
    ∑ f, 16 / fare a e f ≤ budget a := by
  rw [Fintype.sum_prod_type]
  simp only [fare,Fintype.sum_bool]
  simpa only [show (32:ℝ) = 16+16 by norm_num,add_div] using site_sum ha hu e.1

theorem budget_nonneg (a : ℝ) : 0 ≤ budget a :=
  tsum_nonneg (fun i => by unfold tailTerm; positivity)

end XY.Square.Walls.Route
