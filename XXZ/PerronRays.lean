module

public import XXZ.PerronSimplex

/-!
# Positive left and right rays from the strict growth alternative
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

omit [Fintype I] in
theorem Full.ne [Nonempty I] (h : Full v) : v ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact fun he => (h i).ne' (congrFun he i)

theorem right_ray [Nonempty I] (h : Positive A) :
    ∃ (x : ℝ) (r : I → ℝ), 0 < x ∧ Full r ∧ A *ᵥ r = x • r := by
  obtain ⟨x,v,hv,hx,hh,hm⟩ := exists_best h.nn
  have hn : v ≠ 0 := by
    intro e
    have ha : ∑ i, v i = 1 := hv.2
    simp [e] at ha
  have ht := col_pos h hv.1.1 hn
  have he : A *ᵥ v = x • v := by
    by_contra he
    have hp := col_pos h (sub_nonneg.mpr hh) (sub_ne_zero.mpr he)
    rw [mulVec_sub,mulVec_smul] at hp
    have hu : ∀ᶠ y in 𝓝[>] x, ∀ i, y * (A *ᵥ v) i < (A *ᵥ A *ᵥ v) i := by
      rw [eventually_all]
      intro i
      have hi : x * (A *ᵥ v) i < (A *ᵥ A *ᵥ v) i := sub_pos.mp (hp i)
      exact (continuousAt_id.mul continuousAt_const).continuousWithinAt.tendsto.eventually
        (gt_mem_nhds hi)
    obtain ⟨y,hy,hy'⟩ := (hu.and self_mem_nhdsWithin).exists
    exact (show x < y from hy').not_ge (hm y _ (hx.trans (le_of_lt hy')) ht.nn ht.ne
      (fun i => (hy i).le))
  have hx' : 0 < x := hx.lt_of_ne (by
    intro e
    exact ht.ne (by rw [he,← e,zero_smul]))
  exact ⟨x,v,hx',fun i => pos_of_mul_pos_right (show 0 < x*v i by
    simpa only [he,Pi.smul_apply,smul_eq_mul] using ht i) hx,he⟩

structure Rays (A : Matrix I I ℝ) (x : ℝ) (l r : I → ℝ) : Prop where
  left : Full l
  right : Full r
  unit : l ⬝ᵥ r = 1
  col : A *ᵥ r = x • r
  row : l ᵥ* A = x • l

theorem rays [Nonempty I] (h : Positive A) : ∃ x l r, 0 < x ∧ Rays A x l r := by
  obtain ⟨x,r,hx,hr,he⟩ := right_ray h
  obtain ⟨y,l,_,hl,hf⟩ := right_ray (A:=Aᵀ) (fun i j => h j i)
  rw [mulVec_transpose] at hf
  have hp := dot_gt hl hr.nn hr.ne
  have hg := dotProduct_mulVec l A r
  rw [he,hf,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hg
  obtain rfl := mul_right_cancel₀ hp.ne' hg
  refine ⟨x,(l ⬝ᵥ r)⁻¹ • l,r,hx,fun i => mul_pos (inv_pos.mpr hp) (hl i),hr,?_,he,?_⟩
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  rw [smul_vecMul,hf,smul_comm]

end XY.Square.Perron
