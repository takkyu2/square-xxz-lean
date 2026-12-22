module

public import XXZ.WeldSeam

/-!
# Collection of disjoint boundary cylinders and of internal moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

open XY.Square.Weld.Frame
variable {N l : ℕ} (b : α → ℕ → ℤ)

theorem ordinary (g : p.Ready) (F : Frame (p.repaired g) n N l)
    {u : Tape (Bar (n+1))} {U : Tape (Bar (N+1))} (hu : Translates l u U)
    {C : Type} {z : Finset C} {a d : C → Rail α n}
    (ha : Set.InjOn a z) (hd : Set.InjOn d z)
    (ends : ∀ i ∈ z, a i 0 = d i 0 ∧ a i (Fin.last n) = d i (Fin.last n))
    (move : ∀ i ∈ z, showRow b (d i) = showRow b (a i) + u) :
    ∑ i ∈ z, p.localForm (a i) (d i) ≤ p.Z * (p.strip g b N).jump U := by
  have hh := F.rule (showRow (paint b)) (a := normal ∘ a) (b := normal ∘ d)
    (z := z) (U := U)
    (fun _ hx _ hy e => ha hx hy (normal_injective e))
    (fun _ hx _ hy e => hd hx hy (normal_injective e))
    (fun i hi => ⟨congrArg Sum.inl (ends i hi).1,congrArg Sum.inl (ends i hi).2⟩)
    (fun x i hi => F.replace_at (paint b) (s := normal (a i)) (t := normal (d i)) hu (move i hi) x)
  rw [p.repaired_size g] at hh
  exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
    (p.normal_mix g (ends i hi).1 (ends i hi).2).symm)) hh

theorem add_classes {T : Type} (g : p.Ready) (hl : l+n ≤ N) (D : Finset T)
    (z : T → Rail ℤ n) (hz : Set.InjOn z D) (A : T → ℝ) (k : ℕ) (U W : Tape (Bar (N+1)))
    (h : ∀ t ∈ D, A t ≤ p.Z * (2 * ∑ x ∈ Cylinder N l (z t),
      (p.strip g b N).cross k x U W)) :
    ∑ t ∈ D, A t ≤ p.Z * (2 * ∑ x ∈ allRows (N+1), (p.strip g b N).cross k x U W) := by
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← mul_sum]
  have hd : (D : Set T).PairwiseDisjoint (fun t => Cylinder N l (z t)) := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun x hx hy => hne <| hz hi hj <|
      Frame.unique hl (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (p.posZ g).le
  rw [← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => Trial.cross_nn _ _ _ _ _)
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hi).1

omit [DecidableEq I] in
theorem horizontal_value (H D N : Mat I) (d y : ℝ) :
    fee 1 y d H D D N 0 / 2 = y * trace (H*D) - y^2 * d / 4 := by
  simp [fee,adjust]
  ring

end Bundle

end XY.Square.Weld
