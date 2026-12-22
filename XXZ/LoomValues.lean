module

public import XXZ.LoomSign

/-!
# Restoring dyadic scales for the reversible strip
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

variable (h : ∀ i : Site, p.Suitable i)

def bundle : XY.Square.Weld.Bundle Site V where
  S := liftInt S
  M := fun i j => ((2:ℝ)^32)⁻¹ • liftInt (p.M i j)
  R := fun i => ((2:ℝ)^51)⁻¹ • liftInt (p.R i)
  herm := (lift_symm S_symm).eq
  symm := fun i j => by
    rw [conjTranspose_smul,star_trivial,← liftInt_transpose,p.swap_ok (h i) j]
  pos := fun i => (h i).nonneg.smul (by positivity)

theorem value_L (i : Site) :
    (p.bundle h).L i = ((2:ℝ)^51)⁻¹ • liftInt (p.L i) := by
  rw [Bundle.L,p.reversed_ok (h i).rev,liftInt_mul,liftInt_mul]
  simp only [bundle,Matrix.mul_smul,Matrix.smul_mul]

theorem value_total (i : Site) :
    (p.bundle h).subtracted i = ((2:ℝ)^115)⁻¹ • liftInt (p.total i) := by
  rw [Bundle.subtracted,total,lift_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [p.value_L h,liftInt_mul,liftInt_mul]
  simp only [bundle,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  norm_num

theorem value_D (i : Site) :
    (p.bundle h).D i = ((2:ℝ)^115)⁻¹ • liftInt (p.D i) := by
  rw [Bundle.D,p.value_total h,D,lift_sub,lift_scale,smul_sub,smul_smul]
  congr 1
  change ((2:ℝ)^51)⁻¹ • liftInt (p.R i) = _
  norm_num

theorem lift_trace (A : ZM r) :
    trace (liftInt A) = (↑(trace A) : ℝ) := by
  simp [trace,liftInt]

theorem value_node (i : Site) :
    trace ((p.bundle h).L i * (p.bundle h).R i) =
        ((2:ℝ)^102)⁻¹ * trace (p.L i * p.R i) := by
  rw [p.value_L h]
  simp only [bundle,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,
    smul_eq_mul,← liftInt_mul,lift_trace]
  norm_num

theorem value_mass (i : Site) :
    trace ((p.bundle h).L i * (p.bundle h).D i) =
        ((2:ℝ)^166)⁻¹ * trace (p.L i * p.D i) := by
  rw [p.value_L h,p.value_D h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,
    smul_eq_mul,← liftInt_mul,lift_trace]
  norm_num

end Board

end XY.Square.Weld.Loom
