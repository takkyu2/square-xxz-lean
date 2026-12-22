module

public import XXZ.LoomBetween

/-!
# Integer matrix expressions for the two orientations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

def signedArm (x y : ℕ) := S * p.support x y * S

def priceV (x y : ℕ) := trace (p.signedArm y x * p.support x y)

def branch (x a y : ℕ) := p.signedArm a x * p.M x y

def priceH (x y a b : ℕ) := trace (p.branch x a y * p.branch b y a)

variable (h : ∀ j : Site, p.Suitable j)

theorem midV_eq (x y : Site) : midV (p.bundle h) x y =
    ((2:ℝ)^230)⁻¹ * p.priceV x y := by
  rw [midV,p.env_eq h,p.env_eq h,trace_mul_comm _ (p.bundle h).S,priceV,
    ← lift_trace,signedArm]
  simp only [bundle,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,
    liftInt_mul,Matrix.mul_assoc]
  norm_num

theorem midH_eq (x y a b : Site) : midH (p.bundle h) x y a b =
    ((2:ℝ)^294)⁻¹ * p.priceH x y a b := by
  rw [midH,p.env_eq h,p.env_eq h,trace_mul_comm _ (p.bundle h).S,priceH,← lift_trace]
  simp only [branch,signedArm,bundle,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    trace_smul,smul_eq_mul,liftInt_mul,Matrix.mul_assoc]
  rw [show (2:ℝ)^294 = 2^147*2^147 from pow_add _ 147 147]
  norm_num

def turnTest (x y : Rows) := Test.each 19 fun i => Test.each 19 fun j =>
  val 144 y i j == sign i * val 144 x i j * sign j

def checkArm (x y : ℕ) (u v : Rows) :=
  v.length == 19 && p.between x y == u && turnTest u v

theorem arm_ok (h : ∀ j : Site, p.Suitable j) {i j : Site} {u v : Rows}
    (hc : p.checkArm i j u v) :
    v.length = 19 ∧ block 19 144 u = p.support i j ∧
      block 19 144 v = p.signedArm i j := by
  simp only [checkArm,Bool.and_eq_true,beq_iff_eq] at hc
  have hu : block 19 144 u = p.support i j := by rw [← hc.1.2,p.between_ok h i j]
  refine ⟨hc.1.1,hu,?_⟩
  rw [signedArm,← hu]
  ext a b
  rw [S,mul_diagonal,diagonal_mul]
  exact eq_of_beq (Test.each_iff.mp (Test.each_iff.mp hc.2 a) b)

end Board

end XY.Square.Weld.Loom
