module

public import XXZ.IceJoin

/-!
# One-layer change in the frequency of a component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {D B d : ℕ}

def shareAt (u : Story L N) (r : Component u) (z : Mark L N) : ℝ :=
  if atMark u z = r then 1 else 0

def part (D B : ℕ) (u : Story L N) (r : Component u) (z : Mark L N) :=
  Facet.fraction (box D B u z) r

theorem single (u : Story L N) (r : Component u) (z w : Mark L N) :
    uniform (fun i : Fin d => shareAt u r (z+i.val • w)) -
      uniform (fun i : Fin d => shareAt u r (z+w+i.val • w)) ≤ 1/(d:ℝ) := by
  let f := fun i : ℕ => shareAt u r (z+i • w)
  have he (i : ℕ) : z+w+i • w = z+(i+1) • w := by rw [succ_nsmul,add_comm (i • w),add_assoc]
  rw [← uniform_sub,uniform,Fintype.card_fin]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),sum_range_sub']
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold f shareAt
  split_ifs <;> norm_num

theorem along [Nonempty J] (e : Fin d × J ≃ Facet.Grid D B B) (a : J → Mark L N)
    (w : Mark L N) (h : ∀ i j, span L N (e (i,j)) = a j+i.val • w)
    (u : Story L N) (r : Component u) (z : Mark L N) :
    part D B u r z - part D B u r (z+w) ≤ 1/(d:ℝ) := by
  have hv (q : Mark L N) : part D B u r q =
      uniform (fun j => uniform (fun i : Fin d => shareAt u r (q+a j+i.val • w))) := by
    rw [part,Facet.fraction,share_eq]
    refine Eq.trans (b:=uniform (fun i : Facet.Grid D B B => shareAt u r (q+span L N i))) ?_ ?_
    · apply congrArg uniform
      funext i
      unfold box shareAt
      split_ifs <;> rfl
    rw [via e,uniform_outer]
    simp only [h,← add_assoc]
  rw [hv,hv,← uniform_sub]
  refine (uniform_le (g:=fun _ => 1/(d:ℝ)) ?_).trans_eq (uniform_const _)
  intro j
  simp_rw [add_right_comm z w (a j)]
  exact single u r _ _

end XY.Square.Ice
