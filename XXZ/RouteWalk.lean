module

public import Mathlib

/-!
# Multiplicative travel costs and walks visiting a prescribed set
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Route

open Finset

variable {I : Type} [DecidableEq I] {d : I → I → ℝ} {x y z : I} {S T : Finset I} {r s : ℝ}

structure Travel (d : I → I → ℝ) : Prop where
  diag : ∀ x, d x x = 1
  low : ∀ x y, 1 ≤ d x y
  reverse : ∀ x y, d x y = d y x
  via : ∀ x y z, d x z ≤ d x y * d y z
  bridge : ∀ x y z, d x z ≤ 16 * max (d x y) (d y z)

omit [DecidableEq I] in
theorem Travel.pos (h : Travel d) (x y) : 0 < d x y := zero_lt_one.trans_le (h.low x y)

inductive Walk (d : I → I → ℝ) : I → I → Finset I → ℝ → Prop
  | stay (a) : Walk d a a {a} 1
  | step {b c A u} (a) : Walk d b c A u → Walk d a c (insert a A) (d a b * u)

theorem Walk.low (w : Walk d x y S r) (h : Travel d) : 1 ≤ r := by
  induction w with
  | stay => exact le_rfl
  | step a w ih => exact one_le_mul_of_one_le_of_one_le (h.low _ _) ih

theorem Walk.ends (w : Walk d x y S r) : x ∈ S ∧ y ∈ S := by
  induction w with
  | stay => simp
  | step a w ih => exact ⟨mem_insert_self ..,mem_insert_of_mem ih.2⟩

theorem Walk.join (w : Walk d x y S r) (v : Walk d y z T s) :
    Walk d x z (S ∪ T) (r*s) := by
  induction w with
  | stay a => simpa [singleton_union,insert_eq_of_mem v.ends.1] using v
  | step a w ih =>
    rw [insert_union,mul_assoc]
    exact (ih v).step a

theorem edge (d : I → I → ℝ) (x y : I) : Walk d x y {x,y} (d x y) := by
  simpa only [mul_one] using (Walk.stay (d := d) y).step x

theorem Walk.back (w : Walk d x y S r) (h : Travel d) : Walk d y x S r := by
  induction w with
  | stay => exact .stay _
  | @step b c A u a w ih =>
    have he := ih.join (edge d b a)
    rw [show A ∪ {b,a} = insert a A by ext i; simp; have := w.ends.1; grind,mul_comm,h.reverse b a] at he
    exact he

theorem Walk.cut (w : Walk d x y S r) (hz : z ∈ S) :
    ∃ A B u v, Walk d x z A u ∧ Walk d z y B v ∧ S = A ∪ B ∧ r = u*v := by
  induction w with
  | stay a =>
    rw [mem_singleton] at hz
    subst z
    exact ⟨_,_,_,_,.stay _,.stay _,by simp,by simp⟩
  | @step b c A u a w ih =>
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨_,_,_,_,.stay _,w.step _,by simp,by simp⟩
    obtain ⟨S,T,f,g,hs,ht,rfl,rfl⟩ := ih hz
    exact ⟨_,_,_,_,hs.step _,ht,by simp,by rw [mul_assoc]⟩

theorem Walk.root (w : Walk d x x S r) (hy : y ∈ S) : Walk d y y S r := by
  obtain ⟨A,B,u,v,ha,hb,rfl,rfl⟩ := w.cut hy
  rw [union_comm,mul_comm]
  exact hb.join ha

end XY.Square.Walls.Route
