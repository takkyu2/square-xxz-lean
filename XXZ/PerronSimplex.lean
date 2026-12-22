module

public import XXZ.PerronOrder

/-!
# Maximizing the common growth factor of a nonnegative vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}

def simplex (I : Type) [Fintype I] :=
  Set.Icc (0 : I → ℝ) 1 ∩ {v | ∑ i, v i = 1}

theorem normal (hv : 0 ≤ v) (hn : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • v ∈ simplex I := by
  have hs : 0 < ∑ i, v i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun i _ => hv i) ⟨i,mem_univ _,(hv i).lt_of_ne hi.symm⟩
  refine ⟨_,inv_pos.mpr hs,⟨fun i => mul_nonneg (inv_pos.mpr hs).le (hv i),?_⟩,?_⟩
  · intro i
    change (∑ i, v i)⁻¹ * v i ≤ 1
    rw [inv_mul_le_iff₀ hs,mul_one]
    exact single_le_sum (f:=v) (fun i _ => hv i) (mem_univ i)
  change (∑ i, (∑ j, v j)⁻¹ * v i) = 1
  rw [← mul_sum,inv_mul_cancel₀ hs.ne']

theorem simplex_compact (I : Type) [Fintype I] : IsCompact (simplex I) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const)

def menu (A : Matrix I I ℝ) :=
  (Set.Icc 0 (∑ i, ∑ j, A i j)) ×ˢ (simplex I) ∩
    {p : ℝ × (I → ℝ) | p.1 • p.2 ≤ A *ᵥ p.2}

theorem menu_compact (A : Matrix I I ℝ) : IsCompact (menu A) :=
  (isCompact_Icc.prod (simplex_compact I)).inter_right
    (isClosed_le (continuous_fst.smul continuous_snd) (continuous_const.matrix_mulVec continuous_snd))

theorem menu_mem (ha : NN A) (hx : 0 ≤ x) (hv : v ∈ simplex I) (h : x • v ≤ A *ᵥ v) :
    (x,v) ∈ menu A := by
  refine ⟨⟨⟨hx,?_⟩,hv⟩,h⟩
  have he : (∑ i, x * v i) ≤ ∑ i, ∑ j, A i j := by
    refine sum_le_sum fun i _ => (h i).trans ?_
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (ha i j) (hv.1.2 j)
  rw [← mul_sum,show ∑ i, v i = 1 from hv.2,mul_one] at he
  exact he

theorem exists_best [Nonempty I] (ha : NN A) :
    ∃ (x : ℝ) (v : I → ℝ), v ∈ simplex I ∧ 0 ≤ x ∧ x • v ≤ A *ᵥ v ∧
      ∀ y : ℝ, ∀ w : I → ℝ, 0 ≤ y → 0 ≤ w → w ≠ 0 → y • w ≤ A *ᵥ w → y ≤ x := by
  obtain ⟨c,_,hc⟩ := normal (show (0:I → ℝ) ≤ 1 from zero_le_one) one_ne_zero
  have hh := menu_mem ha le_rfl hc (by rw [zero_smul]; exact col_nn ha hc.1.1)
  obtain ⟨⟨x,v⟩,⟨⟨hx,hv⟩,h⟩,hm⟩ := (menu_compact A).exists_isMaxOn ⟨_,hh⟩ continuous_fst.continuousOn
  refine ⟨x,v,hv,hx.1,h,?_⟩
  intro y w hy hw hn hu
  obtain ⟨d,hd,hv⟩ := normal hw hn
  exact hm (menu_mem ha hy hv (by rw [mulVec_smul,smul_comm]; exact smul_le_smul_of_nonneg_left hu hd.le))

end XY.Square.Perron
