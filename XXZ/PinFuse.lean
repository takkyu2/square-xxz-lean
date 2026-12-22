module

public import XXZ.Stat
public import XXZ.PinAdd

/-!
# A nonvanishing contraction uniformly close to the full trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def slot (σ : Config X) : Op X →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun A => changeBasis A σ σ,
    fun _ _ => by simp [basis_add]⟩,fun c A => by simp [basis_smul]⟩ :
    Op X →ₗ[ℂ] ℂ)

def test (X : Type) [Fintype X] (r : ℝ) : Op X →L[ℂ] ℂ :=
  ∑ σ, Disk.mono (fun _ => (r:ℂ)) σ • slot σ

theorem test_eq (r : ℝ) (A : Op X) :
    test X r A = fuse (changeBasis A) (fun _ => (r:ℂ)) := by
  simp only [test,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,fuse]
  exact sum_congr rfl fun σ _ => mul_comm _ _

theorem test_one (A : Op X) : test X 1 A = A.trace := by
  rw [test_eq]
  conv => rhs; rw [← basis_trace A]
  simp [fuse,Disk.mono,leg,Matrix.trace]

theorem test_cont (X : Type) [Fintype X] : Continuous (test X) := by
  unfold test
  simp only [Disk.mono_const]
  fun_prop

theorem test_ne (hr : 0 < r) (hu : r < 1) (ha : Good A) : test X r A ≠ 0 := by
  rw [test_eq]
  apply ha.nz.fuse_ne
  intro _
  simpa [Real.norm_of_nonneg hr.le] using hu

theorem trace_ge (ha : A.IsHermitian) : ‖exp A‖ ≤ ‖(exp A).trace‖ := by
  rw [← one_smul ℂ A,← Complex.ofReal_one,resolve_exp ha,norm_resolve,trace_resolve_one]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simp only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  exact (single_le_sum (f:=fun j => Real.exp (1 * ha.eigenvalues j))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i)).trans (le_abs_self _)

end XY.Square.Pin
