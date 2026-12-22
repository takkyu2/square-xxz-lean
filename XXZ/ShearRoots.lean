module

public import XXZ.ShearBound

/-!
# A pointwise lower estimate from the negative real zeros
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shear

open Upper Polynomial

variable {F : ℂ → ℂ → ℂ} {k n : ℕ} {s r a b : ℝ} {z w : ℂ}

theorem radius (hs : 0 ≤ s) (ha : 0 < a) :
    a^2 ≤ Real.exp (4*s/a) * ((a-s)^2 + s^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*s/a)) (by positivity))
  field_simp
  linarith only [mul_nonneg hs (show 0 ≤ (2*a-3*s)^2 + 7*s^2 by positivity)]

theorem step_root (hs : 0 ≤ s) (h : ∃ a : ℝ, 0 < a ∧ z = -(a:ℂ)) :
    ‖0-z‖^2 ≤ Real.exp (4*s*(1/(0-z)).re) * ‖β*s-z‖^2 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [zero_sub,neg_neg,Complex.norm_real,Real.norm_of_nonneg ha.le,← Complex.ofReal_one,
    ← Complex.ofReal_div,Complex.ofReal_re,Complex.sq_norm,Complex.normSq_apply]
  simp only [β,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  convert radius hs ha using 1
  ring_nf

theorem pack (hs : 0 ≤ s) (l : Multiset ℂ) (hl : ∀ z ∈ l, ∃ a : ℝ, 0 < a ∧ z = -(a:ℂ)) :
    ‖(l.map (fun z => 0-z)).prod‖^2 ≤
      Real.exp (4*s*((l.map (fun z => 1/(0-z))).sum).re) *
        ‖(l.map (fun z => β*s-z)).prod‖^2 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a l ih =>
    simp only [Multiset.forall_mem_cons] at hl
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Complex.add_re,
      mul_add,Real.exp_add,norm_mul,mul_pow]
    rw [mul_mul_mul_comm (Real.exp _)]
    exact mul_le_mul (step_root hs hl.1) (ih hl.2) (sq_nonneg _) (by positivity)

theorem lower (p : ℂ[X]) (hs : 0 ≤ s) (hp : Free p)
    (hc : ∀ z, p.eval (conj z) = conj (p.eval z))
    (h0 : ∀ x : ℝ, 0 ≤ x → p.eval (x:ℂ) ≠ 0) :
    ‖p.eval 0‖^2 ≤ Real.exp (4*s*(Upper.slope p 0).re) * ‖p.eval (β*s)‖^2 := by
  have hl (z : ℂ) (hz : z ∈ p.roots) : ∃ a : ℝ, 0 < a ∧ z = -(a:ℂ) := by
    have he := (mem_roots'.mp hz).2
    have hi : z.im = 0 := (hp.lower hz).antisymm (le_of_not_gt fun ht =>
      hp (conj z) (by rw [Complex.conj_im]; exact neg_pos.mpr ht) (by rw [hc,he,map_zero]))
    have hu : (z.re:ℂ) = z := Complex.ext rfl (by rw [hi,Complex.ofReal_im])
    have hv : z.re < 0 := lt_of_not_ge fun h => h0 z.re h (by rw [hu]; exact he)
    exact ⟨-z.re,neg_pos.mpr hv,by rw [Complex.ofReal_neg,neg_neg,hu]⟩
  have hu := IsAlgClosed.splits p
  rw [hp.sum (by simpa using h0 0 le_rfl),hu.eval_eq_prod_roots 0,hu.eval_eq_prod_roots (β*s),
    norm_mul,norm_mul,mul_pow,mul_pow,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (pack hs _ hl) (sq_nonneg _)

end XY.Square.Shear
