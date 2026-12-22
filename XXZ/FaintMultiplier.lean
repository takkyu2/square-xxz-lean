module

public import XXZ.FaintRoad

/-!
# Multiplying a phase preserves all diagonal probabilities and controls its sine
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def ph (z : ℂ) := if z = 0 then 1 else z / (‖z‖:ℂ)

theorem ph_unit (z : ℂ) : ‖ph z‖ = 1 := by
  unfold ph
  split
  · simp
  rename_i hz
  simp [hz]

theorem back (z : ℂ) : (‖z‖:ℂ)*ph z = z := by
  unfold ph
  split
  · simp_all
  rename_i hz
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

def amplify (v : Wave X) (n : ℕ) : Wave X := fun σ => (‖v σ‖:ℂ)*(ph (v σ))^n

omit [Fintype X] in
theorem amp_norm (v : Wave X) (n : ℕ) (σ : Config X) : ‖amplify v n σ‖ = ‖v σ‖ := by
  simp [amplify,ph_unit]

omit [Fintype X] in
theorem amp_mod (v : Wave X) (n : ℕ) : modulus (amplify v n) = modulus v := by
  ext σ
  simp [modulus,amp_norm]

theorem amp_mass (v : Wave X) (n : ℕ) : mass (amplify v n) = mass v := by
  rw [← mass_modulus,amp_mod,mass_modulus]

theorem power_delta {z : ℂ} (h : ‖z‖ = 1) (n : ℕ) : ‖z^n - 1‖ ≤ n*‖z-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-1 = z*(z^n-1)+(z-1) by rw [pow_succ']; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,h,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem square_delta {z : ℂ} (h : ‖z‖ = 1) : ‖z-1‖^2 = 2*(1-z.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,h]
  simp
  ring

theorem power_cos {z : ℂ} (h : ‖z‖ = 1) (n : ℕ) :
    1 - (z^n).re ≤ (n:ℝ)^2 * (1-z.re) := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (power_delta h n) 2
  rw [square_delta (by rw [norm_pow,h,one_pow]),mul_pow,square_delta h] at he
  linarith only [he]

theorem power_error {z : ℂ} (h : ‖z‖ = 1) (n : ℕ) :
    ‖z^n-1-(n:ℂ)*(z-1)‖ ≤ (n:ℝ)^2 * (1-z.re) := by
  have hp : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq h)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-1-((n+1:ℕ):ℂ)*(z-1) =
      z^n-1-(n:ℂ)*(z-1)+(z^n-1)*(z-1) by push_cast; rw [pow_succ]; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    apply (add_le_add ih (mul_le_mul_of_nonneg_right (power_delta h n) (norm_nonneg _))).trans
    rw [mul_assoc,← sq,square_delta h,Nat.cast_succ]
    linarith only [hp]

end XY.Square.Faint
