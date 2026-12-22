module

public import XXZ.StrandSecond

/-!
# Norm bookkeeping for local insertions in ordered products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def len (v : Wave X) := √(mass v)

theorem len_nn (v : Wave X) : 0 ≤ len v := Real.sqrt_nonneg _

theorem len_sq (v : Wave X) : len v ^ 2 = mass v := Real.sq_sqrt (mass_nonneg _)

theorem len_unit (h : mass v = 1) : len v = 1 := by simp [len,h]

theorem len_zero : len (0 : Wave X) = 0 := by simp [len,mass]

theorem len_scale (z : ℂ) (v : Wave X) : len (z • v) = ‖z‖*len v := by
  rw [len,mass_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),len]

theorem len_add (v w : Wave X) : len (v+w) ≤ len v + len w := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nn _) (len_nn _))
  have h := congrArg Complex.re (br_self (v+w))
  rw [add_br,br_add,br_add,br_self,br_self] at h
  simp only [Complex.add_re,Complex.ofReal_re] at h
  rw [br_re_flip v w] at h
  have hh : (br w v).re ≤ len w*len v := (Complex.re_le_norm _).trans (Time.bound ..)
  rw [add_sq,len_sq,len_sq,len_sq]
  linarith

theorem len_op (A : Op X) (v : Wave X) : len (A *ᵥ v) ≤ ‖A‖ * len v := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (len_nn _))
  rw [mul_pow,len_sq,len_sq]
  exact Pulse.mass_bound ..

theorem len_mul (ha : ‖A‖ ≤ a) (hv : len v ≤ b) : len (A *ᵥ v) ≤ a*b :=
  (len_op ..).trans (mul_le_mul ha hv (len_nn _) ((norm_nonneg _).trans ha))

theorem budget (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hx : 4*(j₀+1:ℝ)*k*δ ≤ r) (n m : ℕ) :
    a*(b*2^m*r^(n+1)) +
      ((j₀+1:ℝ)*(k*δ*a)*b)*2^(k+1+m)*r^n ≤
    a*b*2^(k+m)*r^(n+1) := by
  by_cases hk : k = 0
  · simp [hk,mul_assoc]
  have he : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) hk
  have hh := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ a*b*2^k*2^m*r^n by positivity)
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ a*b*2^m*r^n*r by positivity)
  rw [pow_add (2:ℝ) (k+1) m,pow_add (2:ℝ) k m,pow_succ (2:ℝ) k,pow_succ r n]
  linarith only [hh,ht]

end XY.Square.Strand
