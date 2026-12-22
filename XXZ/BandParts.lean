module

public import XXZ.KickCut
public import XXZ.FaintCeiling
public import XXZ.AimUniform

/-!
# Transverse components, real and imaginary parts of the same average
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def ax (A : Op X) := A + Aᴴ
def ay (A : Op X) := Complex.I • (A - Aᴴ)
def size (A : Op X) (v : Wave X) := mass (ax A *ᵥ v) + mass (ay A *ᵥ v)

omit [Fintype X] in
theorem ax_h (A : Op X) : (ax A).IsHermitian := by simp [ax,IsHermitian,add_comm]

omit [Fintype X] in
theorem ay_h (A : Op X) : (ay A).IsHermitian := by
  rw [IsHermitian,ay,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]

theorem ax_norm (ha : ‖A‖ ≤ a) : ‖ax A‖ ≤ 2*a := by
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add ha (by rw [← star_eq_conjTranspose,norm_star]; exact ha))

theorem ay_norm (ha : ‖A‖ ≤ a) : ‖ay A‖ ≤ 2*a := by
  rw [ay,norm_smul,Complex.norm_I,one_mul,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ha (by rw [← star_eq_conjTranspose,norm_star]; exact ha))

theorem ax_val (v : Wave X) (A : Op X) : Pulse.val v (ax A) = 2*(ev v A).re := by
  rw [Pulse.val,ax,ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,two_mul]

theorem ay_val (v : Wave X) (A : Op X) : Pulse.val v (ay A) = -2*(ev v A).im := by
  simp [Pulse.val,ay,ev_smul,ev_sub,ev_adjoint]
  ring

theorem site_x (x : X) : ax (ladder x false) = pauliX x := by simp [ax,pauliX,ladder_adj]
theorem site_w (x : X) : ay (ladder x false) = W x := by simp [ay,W,ladder_adj]

theorem jacobi (v w : Wave X) : mass (v+w) + mass (v-w) = 2*(mass v+mass w) := by
  have hh := congrArg Complex.re (Faint.parallelogram v w 1)
  simpa only [ev_one,two_mul,Complex.add_re,Complex.ofReal_re] using hh

theorem size_eq (A : Op X) (v : Wave X) :
    size A v = 2*(mass (A *ᵥ v)+mass (Aᴴ *ᵥ v)) := by
  rw [size,ax,ay,add_mulVec,smul_mulVec,sub_mulVec,mass_smul,Complex.norm_I,one_pow,one_mul,jacobi]

theorem size_error (A : Op X) (v : Wave X) :
    |size A v - 4*mass (A *ᵥ v)| ≤ 2 * (‖adOp Aᴴ A‖ * mass v) := by
  have hh := Kick.val_abs v (adOp Aᴴ A)
  rw [adOp,Pulse.val_sub,Pulse.val_square,show Pulse.val v (A*Aᴴ) = mass (Aᴴ *ᵥ v) by
    simpa only [conjTranspose_conjTranspose] using Pulse.val_square v Aᴴ] at hh
  rw [size_eq,adOp,abs_le]
  constructor <;> linarith only [abs_le.mp hh]

theorem val_square_le (hv : mass v = 1) (A : Op X) :
    (Pulse.val v A)^2 ≤ mass (A *ᵥ v) := by
  rw [Pulse.val,← br_ev,← sq_abs]
  have hh := (Complex.abs_re_le_norm _).trans (Time.bound v (A *ᵥ v))
  rw [hv,Real.sqrt_one,one_mul] at hh
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (Real.sq_sqrt (mass_nonneg _))

end XY.Square.Band
