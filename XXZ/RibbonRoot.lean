module

public import XXZ.RibbonDomain

/-!
# A root with a strictly contracted real projection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}

theorem turn (hk : 2 < k) : ∃ z : ℂ, z^k = 1 ∧ z.re^k < 1 := by
  have h := Complex.isPrimitiveRoot_exp k (show k ≠ 0 by omega)
  generalize Complex.exp _ = z at h
  have hh : ‖z‖ = 1 := by
    have he := congrArg norm h.pow_eq_one
    rw [norm_pow,norm_one] at he
    rcases lt_trichotomy ‖z‖ 1 with hlt|heq|hgt
    · exact ((pow_lt_one₀ (norm_nonneg _) hlt (show k ≠ 0 by omega)).ne he).elim
    · exact heq
    exact ((one_lt_pow₀ hgt (show k ≠ 0 by omega)).ne' he).elim
  have hu : |z.re| < 1 := by
    refine lt_of_le_of_ne ((Complex.abs_re_le_norm z).trans_eq hh) ?_
    intro he
    have him : z.im = 0 := by
      have hs := Complex.sq_norm_sub_sq_re z
      rw [hh,← sq_abs z.re,he] at hs
      nlinarith
    have he' : z ^ 2 = 1 := by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp he with e|e
      · rw [show z = 1 by apply Complex.ext <;> simp [him,e],one_pow]
      rw [show z = -1 by apply Complex.ext <;> simp [him,e]]; norm_num
    exact (Nat.not_le.mpr hk) (Nat.le_of_dvd (by decide) (h.dvd_of_pow_eq_one 2 he'))
  exact ⟨z,h.pow_eq_one,(le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hu (by omega))⟩

end XY.Square.Ribbon
