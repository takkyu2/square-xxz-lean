module

public import XXZ.WeldReset

/-!
# Weight of the excluded auxiliary labels in a finite window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace RailSystem

variable (p : RailSystem α I) {s t : Rail α n}

theorem singleton (F : α → ℝ) (i : Fin (n+1)) :
    ∑ s : Rail α n, p.mix n s s * F (s i) =
      ∑ x, trace (p.L x * p.R x) * F x := by
  induction n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp,show i = 0 by omega]
    simp only [mix_zero]
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [sum_back,← ih 0]
      refine sum_congr rfl fun s _ => ?_
      simp only [back_zero,← sum_mul,p.erase_back rfl rfl]
    · rw [sum_front,← ih j]
      refine sum_congr rfl fun s _ => ?_
      simp only [front_succ,← sum_mul,p.erase_front rfl rfl]

end RailSystem

namespace Bundle

variable (p : Bundle α I)

def leak : Color α I → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

omit [DecidableEq I] [Fintype α] [Fintype I] in
theorem normal_injective : Function.Injective (normal (α := α) (I := I) (n := n)) := by
  intro s t he
  funext i
  exact Sum.inl.inj (congrFun he i)

theorem star (h : p.Ready) (i : Fin (n+1)) :
    ∑ s, (p.repaired h).mix n s s * leak (s i) = p.m := by
  rw [(p.repaired h).singleton,Fintype.sum_sum_type]
  simp only [leak,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add,mul_one]
  exact p.extra h

theorem leak_at (s : Rail (Color α I) n)
    (hs : s ∉ univ.image (normal (α := α) (I := I))) :
    1 ≤ ∑ i, leak (s i) := by
  have he : ∃ i z, s i = Sum.inr z := by
    by_contra! hn
    have hm (i) : ∃ x, s i = Sum.inl x := by
      cases hk : s i with
      | inl x => exact ⟨x,rfl⟩
      | inr z => exact False.elim (hn i z hk)
    choose t ht using hm
    exact hs (mem_image.mpr ⟨t,mem_univ _,funext fun i => (ht i).symm⟩)
  obtain ⟨i,z,hi⟩ := he
  have hn (j) (_ : j ∈ univ) : 0 ≤ leak (s j) := by
    cases s j <;> simp [leak]
  simpa only [hi,leak,Sum.elim_inr] using single_le_sum hn (mem_univ i)

theorem small_loss (h : p.Ready) (n : ℕ) (F : Rail (Color α I) n → ℝ)
    (hb : ∀ s, F s ≤ 1) :
    ∑ s, (p.repaired h).mix n s s * F s ≤
      (∑ a, (p.repaired h).mix n (normal a) (normal a) * F (normal a)) + (n+1:ℝ)*p.m := by
  let g (s) := (p.repaired h).mix n s s
  let U := univ.image (normal (α := α) (I := I) (n := n))
  have aux : ∑ s, g s * ∑ i, leak (s i) = (n+1:ℝ)*p.m := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [g,p.star h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; rfl
  change (∑ s, g s * F s) ≤ (∑ a, g (normal a) * F (normal a)) + _
  rw [← sum_image (s := univ) (g := normal (α := α) (I := I) (n := n))
    (f := fun s => g s * F s) normal_injective.injOn,← aux]
  have hu : U ⊆ univ := subset_univ _
  rw [← sum_sdiff hu]
  rw [add_comm]
  apply add_le_add le_rfl
  have hg (s) : 0 ≤ g s := ((p.repaired h).mix_psd n).diag_nonneg
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := univ) (t := U)) ?_)
  · refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hg _)
    exact (hb s).trans (leak_at s (mem_sdiff.mp hs).2)
  exact fun s _ _ => mul_nonneg (hg _) (sum_nonneg fun i _ => by cases s i <;> simp [leak])

end Bundle


end XY.Square.Weld
