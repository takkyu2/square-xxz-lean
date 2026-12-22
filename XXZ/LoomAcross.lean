module

public import XXZ.LoomCylinder

/-!
# Horizontal cylinder weights
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)

theorem upperH (l r : Wing ℤ) (u v : ℤ) : p.upper b k (rowH l r u v) =
    massH p b k l r u v + 8*p.m := by
  rw [Bundle.upper,← sum_filter]
  refine congrArg₂ (· + ·) ?_ (by norm_num)
  let F (s : (Letter b k u × Letter b k v) × Port b k l × Port b k r) :=
    rowH (spread s.2.1) (spread s.2.2) s.1.1.1 s.1.2.1
  have he : ∀ s, rowAt b k (F s) = rowH l r u v := by
    intro s
    unfold F
    rw [readH,paint_spread,paint_spread,s.1.1.2,s.1.2.2]
  have hi : Function.Injective F := by
    intro s t h
    obtain ⟨⟨hx,hy⟩,ha,hb⟩ := rowH_inj h
    exact Prod.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy)) (Prod.ext (spread_inj ha) (spread_inj hb))
  have hs : ∀ t, rowAt b k t = rowH l r u v → ∃ s, F s = t := by
    intro t ht
    obtain ⟨⟨⟨x,y⟩,a,c⟩,rfl⟩ := railsH.surjective t
    change rowAt b k (rowH a c x y) = _ at ht
    rw [readH] at ht
    obtain ⟨⟨hv,hw⟩,ha,hc⟩ := rowH_inj ht
    obtain ⟨s,rfl⟩ := spread_exists ha
    obtain ⟨q,rfl⟩ := spread_exists hc
    exact ⟨((⟨x,hv⟩,⟨y,hw⟩),s,q),rfl⟩
  have eq : (univ.filter fun s => rowAt b k s = rowH l r u v) = univ.image F := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨hs t,by rintro ⟨s,rfl⟩; exact he s⟩
  rw [eq,sum_image hi.injOn,Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type,massH]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [F,localH,curtain]
  exact joint_sum p _ _ _ _ _ _

end XY.Square.Weld.Loom
