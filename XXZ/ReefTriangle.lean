module

public import XXZ.ReefUnits

/-!
# The accumulated disagreement estimate at two consecutive scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem triangle_loss (A : X → Prop) (f g r : X → α) :
    loss A f r ≤ loss A f g + loss A g r := by
  rw [loss,loss,loss,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold diff
  split_ifs <;> first | omega | grind

theorem inflated_loss (h : Split p q) (A : q.Blocks → Prop) (g r : q.Blocks → α) :
    loss (A ∘ h.up) (g ∘ h.up) (r ∘ h.up) = 8*loss A g r := by
  exact inflated h fun i => diff (A i ∧ g i ≠ r i)

theorem mismatch {i j l m u k : ℕ} (hl : l ≤ 8*i) (hu : u ≤ l + 8*m) (hj : 4*j ≤ i)
    (hm : m + 8*j ≤ 8*2^k*j) : u + 8*i ≤ 8*2^(k+1)*i := by
  have hk := show 0 < (2:ℕ)^k by positivity
  have h : 16*2^k*(i-4*j) ≥ 16*(i-4*j) := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hk)
  rw [pow_succ]
  have he : 16*2^k*i = 16*2^k*(i-4*j) + 16*2^k*(4*j) := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel hj]
  rw [show 8*(2^k*2) = 16*2^k by ring]
  rw [he,show 16*2^k*(4*j) = 8*(8*2^k*j) by ring]
  omega

end XY.Square.Reef
