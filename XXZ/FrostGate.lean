module

public import XXZ.FrostDerivative

/-!
# Local multiplication and a diagonal similarity on exact time slices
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

abbrev Field (X : Type) := Config X → ℝ

def diag (V : Field X) : Op X := diagonal fun σ => (V σ:ℂ)

def gauge (f : Field X) : Op X := diag (fun σ => Real.exp (f σ))

def conjugate (f : Field X) (A : Op X) := gauge f * A * gauge (-f)

def drift (t K : ℝ) (V f : Field (Site L)) :=
  diag V + conjugate f (Crown.evolution t K L)

def gate (t K β : ℝ) (V f : Field (Site L)) :=
  exp ((β:ℂ) • diag V) * conjugate f (Crown.raw t K β L)

theorem gauge_inv (f : Field X) : gauge f * gauge (-f) = 1 := by
  rw [gauge,gauge,diag,diag,diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext x
  simp [← Complex.exp_add]

theorem conjugate_zero (A : Op X) : conjugate 0 A = A := by
  have he : gauge (0:Field X) = 1 := by simp [gauge,diag]
  simp [conjugate,he]

theorem gate_zero (t K : ℝ) (V f : Field (Site L)) : gate t K 0 V f = 1 := by
  simp [gate,conjugate,Crown.raw,gauge_inv]

theorem gate_entry (t K β : ℝ) (V f : Field (Site L)) (x y : Config (Site L)) :
    gate t K β V f x y = Crown.raw t K β L x y *
      (Real.exp (β * V x + (f x-f y)) : ℂ) := by
  rw [gate,conjugate,gauge,gauge,diag,diag,diag,← diagonal_smul,Matrix.exp_diagonal,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Pi.coe_exp,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Real.exp_add,sub_eq_add_neg,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.exp_eq_exp_ℂ]
  ring

theorem gate_derivative (t K β : ℝ) (V f : Field (Site L)) :
    HasDerivAt (fun x : ℝ => gate t K (x*β) V f) ((β:ℂ) • drift t K V f) 0 := by
  have he (D : Op (Site L)) :
      HasDerivAt (fun x : ℝ => exp (((x*β:ℝ):ℂ) • D)) ((β:ℂ) • D) 0 := by
    simpa only [zero_smul,exp_zero,zero_mul,one_mul,
      Complex.coe_smul,smul_smul] using! hasDerivAt_exp_smul_const ((β:ℂ) • D) (0:ℝ)
  have h := (he (diag V)).mul (((he (Crown.evolution t K L)).const_mul (gauge f)).mul_const
    (gauge (-f)))
  simpa [gate,conjugate,Crown.raw,drift,gauge_inv,smul_add,Matrix.mul_smul,
    Matrix.smul_mul] using! h

end XY.Square.Frost
