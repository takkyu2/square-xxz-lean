module

public import XXZ.LoomPort

/-!
# Unrestricted cylinder weights and the two exterior contractions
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


def curtain (l : Wing ℤ) (x y : α) :=
  ∑ a : Port b k l, wing p (spread a) (spread a) x y

def massV (l r : Wing ℤ) (u : ℤ) :=
  ∑ x : Letter b k u, clasp p (curtain p b k l x x) (curtain p b k r x x)

def massH (l r : Wing ℤ) (u v : ℤ) :=
  ∑ x : Letter b k u, ∑ y : Letter b k v,
    joint p (curtain p b k l x x) (curtain p b k r y y) x y x y

theorem upperV (l r : Wing ℤ) (u : ℤ) : p.upper b k (rowV l r u) =
    massV p b k l r u + 7*p.m := by
  rw [Bundle.upper,← sum_filter]
  refine congrArg₂ (· + ·) ?_ (by norm_num)
  let F (s : Letter b k u × Port b k l × Port b k r) :=
    rowV (spread s.2.1) (spread s.2.2) s.1.1
  have he : ∀ s, rowAt b k (F s) = rowV l r u := by
    intro s
    unfold F
    rw [readV,paint_spread,paint_spread,s.1.2]
  have hi : Function.Injective F := by
    intro s t h
    obtain ⟨hx,ha,hb⟩ := rowV_inj h
    exact Prod.ext (Subtype.ext hx) (Prod.ext (spread_inj ha) (spread_inj hb))
  have hs : ∀ t, rowAt b k t = rowV l r u → ∃ s, F s = t := by
    intro t ht
    obtain ⟨⟨x,a,c⟩,rfl⟩ := railsV.surjective t
    change rowAt b k (rowV a c x) = _ at ht
    rw [readV] at ht
    obtain ⟨hv,ha,hc⟩ := rowV_inj ht
    obtain ⟨s,rfl⟩ := spread_exists ha
    obtain ⟨q,rfl⟩ := spread_exists hc
    exact ⟨(⟨x,hv⟩,s,q),rfl⟩
  have eq : (univ.filter fun s => rowAt b k s = rowV l r u) = univ.image F := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨hs t,by rintro ⟨s,rfl⟩; exact he s⟩
  rw [eq,sum_image hi.injOn,Fintype.sum_prod_type]
  unfold massV
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [F,localV p rfl rfl,curtain]
  exact clasp_sum p _ _

end XY.Square.Weld.Loom
