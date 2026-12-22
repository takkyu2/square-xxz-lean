module

public import XXZ.TrailWeight

/-!
# Exponential suppression of contributions supported on large pieces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

variable {D : X → Finset I} {F : X → ℝ}

omit [Fintype J] in
theorem group_rare (hg : RouteSym g) (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (hs : Rare w Z s (fun i x => i ∈ D x)) (m : ℕ) (f : Finset (Finset I)) :
    event w (fun x => chunks g (D x) m = f) ≤ Z * Real.exp (-(s*mass f)) := by
  by_cases h : ∃ x, chunks g (D x) m = f
  · obtain ⟨x,hx⟩ := h
    rw [← chunk_card hg (S:=D x) (m:=m) (subset_of_eq hx.symm)]
    refine (event_mono hw ?_).trans (hs (footprint f))
    intro y hy i hi
    obtain ⟨A,ha,hi⟩ := mem_biUnion.mp hi
    rw [← hy] at ha
    exact (in_chunks.mp ha).1.1 hi
  have hn := not_exists.mp h
  simp only [event,hn,ite_false,sum_const_zero]
  positivity

theorem exponential (hg : RouteSym g) (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (hs : Rare w Z (tax J+1) (fun i x => i ∈ D x))
    (hf : ∀ x, F x ≤ w x * Real.exp (mass (chunks g (D x) m))) :
    ∑ x, F x ≤ Z * Real.exp (Fintype.card I * (2*Real.exp (-(m:ℝ)))) := by
  apply distribute (g:=g) (D:=D) _ hz
  intro f _
  have he := group_rare hg hw hz hs m f
  have ha := mul_le_mul_of_nonneg_right he (Real.exp_pos (mass f)).le
  rw [mul_assoc Z,← Real.exp_add,show -((tax J+1)*mass f)+(mass f:ℝ) = -(tax J*mass f) by ring] at ha
  refine le_trans ?_ ha
  simp only [event,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    simpa only [hx] using hf x
  simp

end XY.Square.Tracks
