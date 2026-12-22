module

public import XXZ.TideHop

/-!
# Spatial transitions have zero net temporal increment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

open scoped Fin.CommRing

theorem lateral (ho : 2 ∣ L+3) (i : Fin N) (e : Edge L) :
    Can ho (i,e.1) (i,tip e) ∧ Can ho (i,tip e) (i,e.1) := by
  let v := axis (some e.2) 1
  have hs (d) : |v d| ≤ 1 := axis_small _ _ (by norm_num) d
  have hx : shift (i,e.1) v = (i,tip e) := by
    rcases e with ⟨⟨x,y⟩,_|_⟩ <;> simp [v,axis,shift,slide,tip,step,project]
    · exact Prod.ext rfl (add_zero _)
    exact Prod.ext (add_zero _) rfl
  have he : v none = 0 := rfl
  refine ⟨⟨v,hx,hs,?_⟩,⟨-v,?_,?_,?_⟩⟩
  · simp [he,alt_sign]
  · rw [← hx,shift_add,add_neg_cancel,shift_zero]
  · intro d; rw [Pi.neg_apply,abs_neg]; exact hs _
  simp [he,alt_sign]

theorem bend (ho : 2 ∣ L+3) (i : Fin N) (e : Edge L) :
    Can ho (Coil.enter ho i e.1) (Coil.leave ho i (tip e)) ∧
      Can ho (Coil.enter ho i (tip e)) (Coil.leave ho i e.1) := by
  have hn : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [shade_tip]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  by_cases h : shade ho e.1 = 0 <;>
    simp only [Coil.enter,Coil.leave,hn,h,ne_eq,not_true_eq_false,
      not_false_eq_true,ite_true,ite_false] <;> exact ⟨(lateral ..).1,(lateral ..).2⟩

end XY.Square.Tide
