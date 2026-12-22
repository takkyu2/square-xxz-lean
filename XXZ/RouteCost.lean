module

public import XXZ.RouteWalk

/-!
# The cost of a shortest closed walk and its monotonicity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset

variable {I : Type} [DecidableEq I] {d : I → I → ℝ} {x y z : I} {S T : Finset I} {r s : ℝ}

theorem Walk.trim (w : Walk d x y S r) (h : Travel d) (hy : y ∈ T) :
    ∃ a A u, a ∈ T ∧ Walk d a y A u ∧ S ∩ T ⊆ A ∧ d x a * u ≤ r := by
  induction w with
  | stay =>
    exact ⟨_,_,_,hy,.stay _,inter_subset_left,by rw [h.diag,one_mul]⟩
  | @step b c A u a w ih =>
    by_cases ha : a ∈ T
    · exact ⟨_,_,_,ha,w.step _,inter_subset_left,by rw [h.diag,one_mul]⟩
    obtain ⟨j,U,v,hj,hw,hs,hv⟩ := ih hy
    refine ⟨j,U,v,hj,hw,?_,?_⟩
    · intro i hi
      obtain ⟨hi,ht⟩ := mem_inter.mp hi
      rcases mem_insert.mp hi with rfl|hi
      · exact (ha ht).elim
      · exact hs (mem_inter.mpr ⟨hi,ht⟩)
    calc
      _ ≤ (d a b * d b j)*v := mul_le_mul_of_nonneg_right (h.via ..) (zero_le_one.trans (hw.low h))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (h.pos ..).le

def tours (d : I → I → ℝ) (F : Finset I) :=
  {r | ∃ x A, Walk d x x A r ∧ F ⊆ A}

def cost (d : I → I → ℝ) (F : Finset I) := sInf (tours d F)

theorem available [Nonempty I] (d : I → I → ℝ) (S : Finset I) :
    (tours d S).Nonempty := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty I›
    exact ⟨1,x,_,.stay _,empty_subset _⟩
  | @insert a S _ ih =>
    obtain ⟨r,x,A,w,hx⟩ := ih
    refine ⟨_,_,_,(w.join (edge d x a)).join (edge d a x),?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hh
    · simp
    · exact mem_union_left _ (mem_union_left _ (hx hh))

theorem walk_le (h : Travel d) (w : Walk d x x T r) (hs : S ⊆ T) : cost d S ≤ r :=
  csInf_le ⟨1,fun _ ⟨_,_,w,_⟩ => w.low h⟩ ⟨x,T,w,hs⟩

variable [Nonempty I]

theorem low (h : Travel d) (S : Finset I) : 1 ≤ cost d S :=
  le_csInf (available _ _) fun _ ⟨_,_,w,_⟩ => w.low h

theorem pos (h : Travel d) (S : Finset I) : 0 < cost d S :=
  zero_lt_one.trans_le (low h _)

theorem mono (h : Travel d) (hs : S ⊆ T) : cost d S ≤ cost d T :=
  le_csInf (available _ _) fun _ ⟨_,_,w,hw⟩ => walk_le h w (hs.trans hw)

theorem single (h : Travel d) (x : I) : cost d {x} = 1 :=
  (walk_le h (.stay x) (Subset.refl _)).antisymm (low h _)

omit [Nonempty I] in
theorem pair (h : Travel d) (x y : I) : cost d {x,y} ≤ d x y * d y x :=
  walk_le h ((edge d x y).join (edge d y x)) subset_union_left

theorem glue (h : Travel d) (hx : x ∈ S) (hy : x ∈ T) :
    cost d (S ∪ T) ≤ cost d S * cost d T := by
  rw [← div_le_iff₀ (pos h T)]
  refine le_csInf (available _ _) ?_
  rintro u ⟨i,A,w,hs⟩
  have hu := zero_lt_one.trans_le (w.low h)
  rw [div_le_iff₀ (pos h T),mul_comm,← div_le_iff₀ hu]
  refine le_csInf (available _ _) ?_
  rintro v ⟨j,B,p,ht⟩
  rw [div_le_iff₀ hu,mul_comm]
  exact walk_le h ((w.root (hs hx)).join (p.root (ht hy))) (Finset.union_subset_union hs ht)

end XY.Square.Walls.Route
