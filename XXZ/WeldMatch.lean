module

public import XXZ.WeldLaw

/-!
# The signed off-diagonal sum of any matching bounds a physical hop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I X : Type} [Fintype I] [AddCommGroup X]

namespace Ensemble

variable {R : Type} {z : Finset R} {a b : R → I} {u : Tape X}
  (p : Ensemble I X)

theorem block_trace (ha : Set.InjOn a z) {s : Tape X} (he : ∀ i ∈ z, p.out (a i) = s) :
    ∑ i ∈ z, p.law (a i) (a i) ≤ p.weight s := by
  rw [← sum_image (f := fun i => p.law i i) ha]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => p.psd.diag_nonneg)
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,he r hr⟩

theorem block_match (ha : Set.InjOn a z) (hb : Set.InjOn b z)
    {s t : Tape X} (hs : ∀ i ∈ z, p.out (a i) = s) (ht : ∀ i ∈ z, p.out (b i) = t) :
    |∑ i ∈ z, p.law (a i) (b i)| ≤ p.trial.amp s * p.trial.amp t := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun i _ => matrix_off_diag p.psd (a i) (b i))
  refine le_trans (sum_sqrt_mul_sqrt_le z (f := fun i => p.law (a i) (a i))
    (g := fun i => p.law (b i) (b i)) (fun _ => p.psd.diag_nonneg) (fun _ => p.psd.diag_nonneg)) ?_
  exact mul_le_mul (sqrt_le_sqrt (p.block_trace ha hs)) (sqrt_le_sqrt (p.block_trace hb ht))
    (sqrt_nonneg _) (sqrt_nonneg _)

theorem match_if (ha : Set.InjOn a z) (hb : Set.InjOn b z)
    (he : ∀ i ∈ z, p.out (b i) = p.out (a i) + u)
    (P : Tape X → Prop) (hk : ∀ i ∈ z, P (p.out (a i))) :
    |∑ i ∈ z, p.law (a i) (b i)| ≤
      ∑ s ∈ p.trial.live, if P s then p.trial.amp s * p.trial.amp (s+u) else 0 := by
  let U := univ.image p.out
  have hm : ∀ i ∈ z, p.out (a i) ∈ U := fun i _ => mem_image_of_mem _ (mem_univ _)
  rw [sum_subset (show p.trial.live ⊆ U from filter_subset _ _) (by
        intro s _ hs
        rw [p.trial.dead hs,zero_mul,ite_self]),
      ← sum_fiberwise_of_maps_to (g := fun i => p.out (a i)) hm (fun i => p.law (a i) (b i))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  by_cases h : P s
  · rw [ite_eq_left h]
    exact p.block_match (ha.mono (filter_subset _ _)) (hb.mono (filter_subset _ _))
      (fun i hi => (mem_filter.mp hi).2)
      (fun i hi => by rw [he _ (mem_filter.mp hi).1,(mem_filter.mp hi).2])
  have hx : (z.filter fun i => p.out (a i) = s) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact h (hi' ▸ hk i hi)
  rw [ite_eq_right h,hx,sum_empty,abs_zero]

theorem match_jump (ha : Set.InjOn a z) (hb : Set.InjOn b z)
    (he : ∀ i ∈ z, p.out (b i) = p.out (a i) + u) :
    |∑ i ∈ z, p.law (a i) (b i)| ≤ p.trial.jump u := by
  simpa only [ite_true,Trial.jump] using p.match_if ha hb he (fun _ => True) (by simp)

theorem match_entry (ha : Set.InjOn a z) (hb : Set.InjOn b z) (h : ℕ) (x : X)
    (he : ∀ i ∈ z, p.out (b i) = p.out (a i) + u)
    (hx : ∀ i ∈ z, p.out (a i) h = x) :
    |∑ i ∈ z, p.law (a i) (b i)| ≤ p.trial.entry h x u :=
  p.match_if ha hb he (fun s => s h = x) hx

end Ensemble

end XY.Square.Weld
