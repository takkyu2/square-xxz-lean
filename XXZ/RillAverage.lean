module

public import XXZ.RillShift

/-!
# Pointwise control of the averaged corrector by the integrated strip cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def combine (G : Finset (Site L)) (g : SwapTail.Test (Site L)) (σ) :=
  (∑ y ∈ G, moved g y σ) / (G.card:ℝ)

def load (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) (G : Finset (Site L)) :=
  ∑ i : Edge L, cost ψ g (flag G i.1) i

theorem load_nn (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) (G : Finset (Site L)) :
    0 ≤ load ψ g G := sum_nonneg fun _ _ => cost_nn ..

theorem averaged (hi : UniformWave ψ) (g : SwapTail.Test (Site L)) (G : Finset (Site L))
    (i : Edge L) :
    G.card * cost ψ (combine G g) (overlap G i.1) i ≤ load ψ g G := by
  let F := fun j : Edge L => cost ψ g (flag G j.1) j
  have hh : (∑ y ∈ G, F (reposition y i)) ≤ load ψ g G := by
    have hu : Set.InjOn (fun y => reposition y i) ↑G := by
      intro x _ y _ he
      exact add_right_cancel (congrArg Prod.fst he : x+i.1 = y+i.1)
    rw [← sum_image hu]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cost_nn ..)
  apply le_trans _ hh
  have he (y : Site L) : F (reposition y i) = cost ψ (moved g y) (flag G (y+i.1)) i :=
    (cost_moved hi g y _ _).symm
  simp only [he,cost]
  rw [sum_comm (s:=G),mul_sum]
  apply sum_le_sum
  intro σ _
  let f (y : Site L) := flag G (y+i.1)*Pass.drive i σ + moved g y σ - moved g y (stepAt i σ)
  have hv : overlap G i.1 * Pass.drive i σ + combine G g σ - combine G g (stepAt i σ) =
      (∑ y ∈ G, f y) / (G.card:ℝ) := by
    rw [overlap,combine,combine,div_mul_eq_mul_div,← add_div,← sub_div,sum_mul,
      ← sum_add_distrib,← sum_sub_distrib]
  rw [hv,mul_left_comm,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mean_square G f) (by positivity)

theorem strain_control (hi : UniformWave ψ) (g : SwapTail.Test (Site L)) (hg : 0 < (G.card:ℝ))
    (i : Edge L) :
    cost ψ (combine G g) (overlap G i.1) i ≤ (√(load ψ g G / G.card))^2 := by
  rw [Real.sq_sqrt (div_nonneg (load_nn ..) hg.le),le_div_iff₀' hg]
  exact averaged hi g G i

end XY.Square.Rill
