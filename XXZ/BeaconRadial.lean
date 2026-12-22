module

public import XXZ.BeaconRead

/-!
# Coercivity of the positive overlap with the raw sample
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

def modulusOp (A : Op X) (n : ℕ) := (Azimuth.unit A n)ᴴ * A

theorem abs_op (A : Op X) (n : ℕ) :
    modulusOp A n = readout A (fun x => gain x n*x) := by
  rw [modulusOp,Azimuth.unit,conjTranspose_mul,read_real,mul_assoc,← read_id A,read_mul]

theorem abs_adj (A : Op X) (n : ℕ) :
    (Azimuth.unit A n)ᴴ * A = Aᴴ * Azimuth.unit A n := by
  have hh : (modulusOp A n)ᴴ = modulusOp A n := by rw [abs_op,read_real]
  rw [modulusOp,conjTranspose_mul,conjTranspose_conjTranspose] at hh
  exact hh.symm

theorem other_abs (A : Op X) (n : ℕ) :
    Azimuth.unit A n * Aᴴ = A * (Azimuth.unit A n)ᴴ := by
  simpa only [← unit_star,conjTranspose_conjTranspose] using abs_adj Aᴴ n

theorem abs_square (A : Op X) (n : ℕ) :
    Aᴴ*A - modulusOp A n * modulusOp A n = Aᴴ*A * errorTerm (Azimuth.unit A n) := by
  rw [abs_op,unit_error,← read_id A,read_mul,read_mul,read_sub]
  congr 1; funext x; unfold mag; ring

theorem len_scale_op (ha : 0 ≤ a) (A : Op X) (v : Wave X) :
    len (((a:ℂ) • A) *ᵥ v) = a * len (A *ᵥ v) := by
  rw [smul_mulVec,len_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem abs_lower (ha : ‖A‖ ≤ 1) (_hc : 0 ≤ c) (v : Wave X) (n : ℕ) :
    c*len ((modulusOp A n-(c:ℂ) • 1) *ᵥ v) ≤
      len ((modulusOp A n*modulusOp A n-((c:ℂ)^2) • 1) *ᵥ v) := by
  have hh (w : Wave X) : c*len w ≤ len ((modulusOp A n+(c:ℂ) • 1) *ᵥ w) := by
    by_cases hz : len w = 0
    · rw [hz,mul_zero]; exact len_nn _
    have he := Azimuth.forward ha w n
    rw [br_mul] at he
    have ht := len_real w ((modulusOp A n+(c:ℂ) • 1) *ᵥ w)
    rw [br_ev,ev_add,ev_smul,ev_one,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,
      modulusOp] at ht
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (len_nn w) (Ne.symm hz))
    rw [modulusOp]
    linarith only [he,ht,mass_nonneg (A *ᵥ w),congrArg (c*·) (len_sq w)]
  apply (hh _).trans_eq
  rw [mulVec_mulVec,Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,one_mul,Matrix.mul_smul,
    mul_one,smul_sub,smul_smul,pow_two]
  congr 2
  abel

theorem rejected (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (n : ℕ) :
    len ((Aᴴ*A-modulusOp A n*modulusOp A n) *ᵥ v) ≤ √(down n) := by
  rw [abs_square,← mulVec_mulVec,← mulVec_mulVec]
  exact (len_contract (Cloud.adj_le ha) _).trans (Real.sqrt_le_sqrt (removed ha hv n))

end XY.Square.Beacon
