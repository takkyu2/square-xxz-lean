module

public import XXZ.ResponseSchwarz

/-!
# Ladder insertion ratios are holomorphic in tilted fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}

structure Family (J : ℂ → Op X) : Prop where
  diff : Differentiable ℂ J
  good : ∀ z ∈ disk, Upper.Good (J z)
  zero : ∃ H : Op X, H.IsHermitian ∧ J 0 = exp H

def arm (i : X) (b : Bool) := Complex.I • signed i b
def taps (d : Word X) : Op X := (d.map fun k => 1 + arm k.1 k.2).prod

theorem arm_good (i : X) (b : Bool) (hz : 0 ≤ z.re) : Upper.Good (1 + z • arm i b) := by
  have h := (ladder_line i b (s:=1) zero_le_one).good (z*Complex.I) (by simpa)
  simpa [pulse,arm,smul_smul] using h

theorem taps_good (d : Word X) : Upper.Good (taps d) := by
  induction d with
  | nil => simpa [taps] using (good_one (X:=X))
  | cons i d ih =>
    have h := arm_good i.1 i.2 (z:=1) (by simp)
    rw [one_smul] at h
    exact h.mul ih

def quot (φ : Op X →L[ℂ] ℂ) (J : ℂ → Op X) (U V : Op X) (z : ℂ) :=
  φ (J z * U * V) / φ (J z * V)

theorem Family.diffQuot (h : Family J) (hr : 0 < r) (hu : r < 1) (hv : Upper.Good V) (U : Op X) :
    DifferentiableOn ℂ (quot (test X r) J U V) disk := by
  exact ((test X r).differentiable.comp ((h.diff.mul_const U).mul_const V)).differentiableOn.div
    ((test X r).differentiable.comp (h.diff.mul_const V)).differentiableOn
    (fun z hz => test_ne hr hu ((h.good _ hz).mul hv))

theorem Family.rightQuot (h : Family J) (hr : 0 < r) (hu : r < 1) (hv : Upper.Good V)
    (i : X) (b : Bool) (hz : z ∈ disk) :
    quot (test X r) J (1 + arm i b) V z ∈ right := by
  rw [quot,mul_add,mul_one,add_mul,map_add]
  apply affine_ratio
  intro w hw
  have ht := test_ne hr hu (((h.good _ hz).mul (arm_good i b hw)).mul hv)
  simpa only [mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,map_add,map_smul,
    smul_eq_mul] using ht

end XY.Square.Response
