module

public import XXZ.CrossingSpectrum

/-!
# Top coefficient of a centered real-rooted polynomial from its quadratic term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Polynomial Upper

variable {u : Multiset ℂ} {p q : ℂ[X]} {n d k : ℕ} {x a b s t r ε : ℝ} {w z : ℂ}

theorem product_bound (hu : ∀ z ∈ u, z.im = 0) (hx : 0 < x) :
    ‖(form u).coeff u.card‖^2 ≤ x^u.card * Real.exp (spread u/x-u.card) := by
  induction u using Multiset.induction_on with
  | empty =>
    have he : form 0 = 1 := by simp [form]
    simp only [spread,he,coeff_one,Multiset.card_zero,Nat.cast_zero,pow_zero]
    norm_num
  | cons w u ih =>
    rw [Multiset.forall_mem_cons] at hu
    have ht : ‖w‖^2 ≤ x * Real.exp (‖w‖^2/x-1) := by
      rw [mul_comm,← div_le_iff₀ hx]
      linarith only [Real.add_one_le_exp (‖w‖^2/x-1)]
    rw [Multiset.card_cons,form_next,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (form_degree u)),zero_add,norm_mul,
      mul_pow,spread_step hu.1,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul ht (ih hu.2) (sq_nonneg _) (by positivity)).trans_eq
    rw [show (spread u + ‖w‖^2)/x - (↑u.card + 1) =
      ‖w‖^2/x - 1 + (spread u/x-u.card) by ring,Real.exp_add,pow_succ]
    ring

theorem centered (h : Free p) (h₀ : p.eval 0 ≠ 0)
    (hc : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z))
    (hd : p.natDegree ≤ d+d) (hm : p.coeff 1 = 0)
    (hx : 0 < x) (he : -(p.coeff 2 / p.eval 0).re ≤ d*x) :
    ‖p.coeff (d+d)‖ ≤ ‖p.eval 0‖ * x^d := by
  rcases hd.eq_or_lt with hd|hd
  · obtain ⟨u,hu,h₁,h₂⟩ := factor h h₀ hc
    have hh (i : ℕ) : p.coeff i = p.eval 0 * (form u).coeff i := by
      simpa only [coeff_C_mul] using congrArg (fun q : ℂ[X] => q.coeff i) h₂
    have h₃ : (form u).coeff 1 = 0 := (mul_eq_zero.mp ((hh _).symm.trans hm)).resolve_left h₀
    rw [hh 2,mul_div_cancel_left₀ _ h₀] at he
    have hf : spread u/x-u.card ≤ 0 := by
      rw [spread,h₃,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,Complex.neg_re,two_mul,
        Complex.add_re,sub_nonpos,div_le_iff₀ hx,hu,hd,Nat.cast_add]
      linarith only [he]
    have hg := (product_bound h₁ hx).trans (mul_le_of_le_one_right (pow_nonneg hx.le _)
      (Real.exp_le_one_iff.mpr hf))
    rw [hu,hd,pow_add x,← sq] at hg
    rw [hh,norm_mul]
    exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq hg (by positivity)) (norm_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt hd,norm_zero]
  positivity

end XY.Square.Crossing
