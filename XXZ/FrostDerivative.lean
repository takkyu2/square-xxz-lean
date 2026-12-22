module

public import XXZ.FrostNorm

/-!
# Strict logarithmic norm bounds hold along every sufficiently fine mesh
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

theorem compare_steps {f g : ℝ → Op X} (hf : HasDerivAt f A 0)
    (hg : HasDerivAt g A 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) * ‖f (dt n)-g (dt n)‖) atTop (𝓝 0) := by
  have ht := ((first_order hf hf₀).sub (first_order hg hg₀)).norm
  simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (Nat.cast_nonneg _),sub_self,norm_zero] using ht

theorem exp_gap (a c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (Real.exp (dt n*c) - Real.exp (dt n*a)))
      atTop (𝓝 (c-a)) := by
  have h (b : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (x*b)) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).exp)
  have hh := (first_order (h c) (by simp)).sub (first_order (h a) (by simp))
  simpa only [smul_eq_mul,← mul_sub,sub_sub_sub_cancel_right] using hh

theorem eventually_exp {f : ℝ → Op X} (hf : HasDerivAt f A 0) (hf₀ : f 0 = 1)
    (ha : A.IsHermitian) (hb : ∀ v, mass v = 1 → (ev v A).re ≤ a) (hc : a < c) :
    ∀ᶠ n in atTop, ‖f (dt n)‖ ≤ Real.exp (dt n*c) := by
  let g := fun x : ℝ => exp (x • A)
  have hg : HasDerivAt g A 0 := by simpa [g] using hasDerivAt_exp_smul_const A (0:ℝ)
  have h := (compare_steps hf hg hf₀ (by simp [g])).eventually_lt
    (exp_gap a c) (sub_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  have he : ‖g (dt n)‖ ≤ Real.exp (dt n*a) := by
    simpa only [Complex.coe_smul] using Ray.exp_norm ha hb
      (show 0 ≤ dt n by unfold dt; positivity)
  have hd := (mul_lt_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)).mp hn
  linarith [norm_le_norm_sub_add (f (dt n)) (g (dt n))]

theorem eventually_norm {f : ℝ → Op X} (hf : HasDerivAt f A 0) (hf₀ : f 0 = 1)
    (hb : ∀ v, mass v = 1 → (ev v A).re ≤ a) (hc : a < c) :
    ∀ᶠ n in atTop, ‖f (dt n)‖ ≤ Real.exp (dt n*c) := by
  have hh : HasDerivAt (fun x => star (f x) * f x) (Aᴴ + A) 0 := by
    simpa [hf₀,star_eq_conjTranspose] using! hf.star.mul hf
  have ha : (Aᴴ + A).IsHermitian := by simp [IsHermitian,add_comm]
  have he (v : Wave X) (hv : mass v = 1) : (ev v (Aᴴ+A)).re ≤ 2*a := by
    rw [ev_add,ev_adjoint,Complex.add_re,Complex.conj_re]
    linarith [hb v hv]
  filter_upwards [eventually_exp hh (by simp [hf₀]) ha he (show 2*a < 2*c by linarith)] with n hn
  rw [CStarRing.norm_star_mul_self,← sq,show dt n*(2*c) = 2*(dt n*c) by ring,two_mul,Real.exp_add,← sq] at hn
  exact le_of_sq_le_sq hn (Real.exp_pos _).le

end XY.Square.Frost
