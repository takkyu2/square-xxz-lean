module

public import XXZ.BootControl

/-!
# A summable difference estimate and an explicit finite telescoping bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ} {k : ℕ}

theorem norm_dif {X : Type} [Fintype X] (x y : Wave X) :
    √(mass x) ≤ √(mass y) + √(mass (y-x)) := by
  have hx := mass_nonneg x
  have hy := mass_nonneg y
  have hz := mass_nonneg (y-x)
  have he : mass (y-x) = mass x + mass y - 2*(br y x).re := by
    rw [← Complex.ofReal_re (mass (y-x)),← br_self,br_sub,sub_br,sub_br,br_self,br_self,
      Complex.sub_re,Complex.sub_re,Complex.sub_re,br_re_flip x y,Complex.ofReal_re,Complex.ofReal_re]
    ring
  have hs : (√(mass x) - √(mass y))^2 ≤ (√(mass (y-x)))^2 := by
    rw [Real.sq_sqrt hz,he]
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
      (Complex.re_le_norm _).trans (Time.bound y x)]
  have := le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  linarith

theorem step_decay {B : ℝ} (hk : 4 ≤ k) (hc : 0 ≤ A) (hn : 0 < n) (hd : 0 < δ) (hb : 1 ≤ B)
    (hB : 2+16*(A+1)^3 ≤ 8*δ*B^2)
    (ha : 8*δ*r ≤ 2*(((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ + 16*(spread A k n)^3) :
    √r ≤ B/(n:ℝ)^(k+2) := by
  have hu : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : ((n:ℝ)^((k+2)*2)) ≤ (((n+1:ℕ):ℝ)^((k+2)*2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hx := inv_anti₀ (by positivity) hv
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*δ)
  have ht : (spread A k n)^3 ≤ (A+1)^3 / (n:ℝ)^((k+2)*2) := by
    rw [spread,div_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hu (by omega))
  apply (ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 16)))).trans
  rw [div_pow,← pow_mul,div_eq_mul_inv,div_eq_mul_inv]
  linarith only [hx,mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ ((n:ℝ)^((k+2)*2))⁻¹)]

theorem telescope {B : ℝ} (hn : 0 < n) (hb : 0 ≤ B) :
    2*B / ((n+1:ℕ):ℝ)^(k+1) + B / (n:ℝ)^(k+2) ≤ 2*B / (n:ℝ)^(k+1) := by
  have hu : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  push_cast
  have he : 2*B / (n+1:ℝ)^(k+1) ≤ 2*B / ((n:ℝ)^k*(n+1)) := by
    rw [pow_succ]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  apply (add_le_add_left he _).trans
  rw [pow_succ (n:ℝ) (k+1), pow_succ (n:ℝ) k]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hu hb]

end XY.Square.Bootstrap
