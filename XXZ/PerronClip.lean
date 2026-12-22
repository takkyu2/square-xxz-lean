module

public import XXZ.PerronRelabel

/-!
# Clipping the amplitude ratio across a positive bond produces a signed gain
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
variable [DecidableEq I]
variable {p q : Equiv.Perm I}

def excess (r : I → ℝ) (p : Equiv.Perm I) (b : ℝ) (i : I) := max (r (p i) - b*r i) 0

omit [Fintype I] [DecidableEq I] in
theorem excess_nn (r : I → ℝ) (p : Equiv.Perm I) (b : ℝ) : 0 ≤ excess r p b :=
  fun _ => le_max_right ..

theorem excess_le (hr : 0 ≤ r) (hb : 0 ≤ b) (p : Equiv.Perm I) :
    excess r p b ≤ perm p *ᵥ r := by
  rw [perm_col]
  exact fun i => max_le (sub_le_self _ (mul_nonneg hb (hr i))) (hr _)

omit [DecidableEq I] in
theorem Metzler.at_zero (ha : Metzler A) (hu : 0 ≤ u) (hi : u i = 0) :
    0 ≤ (A *ᵥ u) i := by
  refine sum_nonneg fun j _ => ?_
  by_cases he : i = j
  · subst j; rw [hi,mul_zero]
  exact mul_nonneg (ha i j he) (hu j)

omit [DecidableEq I] in
theorem Metzler.at_bond (ha : Metzler A) (h : bondBound A p t)
    (hu : 0 ≤ u) (hi : u i = 0) : t * u (p i) ≤ (A *ᵥ u) i := by
  by_cases he : i = p i
  · rw [← he,hi,mul_zero]
    exact ha.at_zero hu hi
  refine (mul_le_mul_of_nonneg_right (h i he) (hu _)).trans ?_
  refine single_le_sum (f:=fun j => A i j*u j) (fun j _ => ?_) (mem_univ _)
  by_cases he : i = j
  · subst j; rw [hi,mul_zero]
  exact mul_nonneg (ha i j he) (hu j)

def bracket (A B : Matrix I I ℝ) := A*B - B*A

theorem clipped (ha : Metzler A) (ht : 0 ≤ t) (h : bondBound A p t)
    (hp : Function.Involutive p) (hr : 0 ≤ r) (he : A *ᵥ r = x • r)
    (hb : 1 ≤ b) (hc : NN C) (hd : Below (bracket (perm p) A) C) :
    x • excess r p b + (t*(b-1)) • excess r p b ≤ A *ᵥ excess r p b + C *ᵥ r := by
  let u := perm p *ᵥ r - b • r
  let v := excess r p b
  have hh : 0 ≤ v - u := by
    apply sub_nonneg.mpr
    unfold u
    rw [perm_col]
    exact fun i => le_max_left ..
  intro i
  change x * v i + t*(b-1)*v i ≤ (A *ᵥ v) i + (C *ᵥ r) i
  by_cases hi : r (p i) - b*r i ≤ 0
  · have hv : v i = 0 := max_eq_right hi
    rw [hv,mul_zero,mul_zero,add_zero]
    exact add_nonneg (ha.at_zero (excess_nn r p b) hv) (col_nn hc hr i)
  have hu : u i = v i := by
    simp only [u,v,perm_col,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,excess,
      max_eq_left (le_of_not_ge hi)]
  have hg := ha.at_bond h hh (show (v-u) i = 0 by simp [hu])
  have h₁ : (b-1)*v i ≤ (v-u) (p i) := by
    have hh' : r i ≤ r (p i) := by
      linarith only [hi,mul_le_mul_of_nonneg_right hb (show 0 ≤ r i from hr i)]
    have h₂ := mul_le_mul_of_nonneg_left
      (show v i ≤ r (p i) by simpa only [perm_col,Function.comp_apply] using excess_le hr (zero_le_one.trans hb) p i) (sub_nonneg.mpr hb)
    have hv : 0 ≤ v (p i) := excess_nn r p b _
    simp only [Pi.sub_apply,u,perm_col,Function.comp_apply,hp i,Pi.smul_apply,smul_eq_mul]
    linarith only [hh',h₂,hv]
  simp only [mulVec_sub,Pi.sub_apply] at hg h₁
  have h₂ : x * u i - (A *ᵥ u) i ≤ (C *ᵥ r) i := by
    refine le_trans (le_of_eq ?_) (op_le hd hr i)
    simp only [u,bracket,sub_mulVec,mulVec_sub,mulVec_smul,← mulVec_mulVec,he,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hu] at h₂
  linarith only [hg,h₂,mul_le_mul_of_nonneg_left h₁ ht]

end XY.Square.Perron
