module

public import XXZ.FaintSlope
public import XXZ.FaintMatch

/-!
# A directional derivative of the modulus detects the imaginary one-site amplitude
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

theorem ladder_mod (x : X) (v : Wave X) :
    ladder x false *ᵥ modulus v = modulus (ladder x false *ᵥ v) := by
  funext σ
  simp only [modulus,ladder_apply]; split <;> simp

def bent (u : Wave X) (A : Op X) (s : ℝ) :=
  modulus (u + (Complex.I * s) • (A *ᵥ u))

theorem bend_site (v : Wave X) (A : Op X) (x : X) (hu : mass v = 1)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |(br (bent v A s) (ladder x false *ᵥ modulus v)).re -
      (ev (modulus v) (ladder x false)).re + s*a*(ev v (ladder x false)).im| ≤
    (s*a)^2 + s * (mismatch v x A + √(mass (A *ᵥ modulus v - (a:ℂ) • modulus v))) := by
  let z := ladder x false *ᵥ v
  let g := A *ᵥ modulus v - (a:ℂ) • modulus v
  have hz : mass z ≤ 1 := (ladder_contracts ..).trans_eq hu
  have hc (u : Wave X) : ∑ σ, ‖z σ‖ * ‖u σ‖ ≤ √(mass u) :=
    (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hz))
  have hv := hc v
  rw [hu,Real.sqrt_one] at hv
  apply le_trans _ (add_le_add
    (mul_le_of_le_one_right (sq_nonneg (s*a)) hv)
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (mismatch v x A)) (hc g)) hs))
  rw [← br_ev (modulus v),ladder_mod]
  simp only [br,bent,ev,Complex.re_sum,Complex.im_sum,modulus,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib,mismatch,ladder_mod]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun σ _ => ?_
  have ht := bend_transfer (v σ) (z σ) ((A *ᵥ v) σ) ((A *ᵥ modulus v) σ) hs ha
  simp only [g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [mul_comm,mul_left_comm,mul_assoc,z,modulus] using ht

end XY.Square.Faint
