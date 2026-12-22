module

public import XXZ.FaintPerturb

/-!
# A phase-sensitive Taylor bound without division by an occupation amplitude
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

theorem bend (hx : 0 < a) (hb : |b-a| ≤ s*a)
    (he : b^2 = a^2 + (s*a)^2 - 2*a*s*d) :
    |b-a+s*d| ≤ s^2*a := by
  have h := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  apply le_of_mul_le_mul_left _ hx
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,abs_le]
  constructor <;> linarith only [he,h,sq_nonneg (b-a),sq_nonneg (s*a)]

theorem bend_norm (u z : ℂ) (hs : 0 ≤ s) :
    |‖(‖z‖:ℂ)*u + Complex.I*s*((‖u‖:ℂ)*z)‖ - ‖z‖*‖u‖ + s*(conj u*z).im| ≤
      s^2*(‖z‖*‖u‖) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hz : z = 0
  · simp [hz]
  apply bend (mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hu))
  · have hh := abs_norm_sub_norm_le ((‖z‖:ℂ)*u + Complex.I*s*((‖u‖:ℂ)*z)) ((‖z‖:ℂ)*u)
    rw [add_sub_cancel_left,norm_mul (‖z‖:ℂ),norm_mul,norm_mul,norm_mul,
      Complex.norm_I,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_norm,abs_norm,abs_of_nonneg hs,
      one_mul,mul_comm ‖u‖] at hh
    exact hh
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.conj_re,Complex.conj_im]
  have hu' := Complex.sq_norm u
  have hz' := Complex.sq_norm z
  rw [Complex.normSq_apply] at hu' hz'
  rw [mul_pow,mul_pow,mul_pow,hu',hz']
  ring_nf
  rw [hu',hz']
  ring

theorem bend_transfer (u z w A : ℂ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    |‖z‖*‖u+Complex.I*s*w‖ - ‖z‖*‖u‖ + (s*a)*(conj u*z).im| ≤
      (s*a)^2 * (‖z‖*‖u‖) + s * (‖(‖z‖:ℂ)*w-A*z‖ + ‖A-(a:ℂ)*‖u‖‖*‖z‖) := by
  let x := (‖z‖:ℂ)*u + Complex.I*((s*a:ℝ):ℂ)*((‖u‖:ℂ)*z)
  have he := abs_norm_sub_norm_le ((‖z‖:ℂ)*(u+Complex.I*s*w)) x
  have h₁ := bend_norm u z (mul_nonneg hs ha)
  have h₂ : (‖z‖:ℂ)*(u+Complex.I*s*w) - x =
      Complex.I * s * (((‖z‖:ℂ)*w-A*z) + (A-(a:ℂ)*‖u‖)*z) := by
    unfold x
    rw [Complex.ofReal_mul]
    ring
  rw [h₂,norm_mul (‖z‖:ℂ),norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_I,Real.norm_eq_abs,Real.norm_eq_abs,abs_norm,abs_of_nonneg hs,one_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (norm_add_le ..) hs)
  rw [norm_mul (A-_)] at hh
  change |‖x‖ - _ + _| ≤ _ at h₁
  rw [abs_le] at hh h₁ ⊢
  constructor <;> linarith only [hh.1,hh.2,h₁.1,h₁.2]

end XY.Square.Faint
