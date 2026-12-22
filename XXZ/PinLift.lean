module

public import XXZ.PinAffine

/-!
# Insertion comparison in the Lie product formula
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

def Ready (A : Op X) := ∀ s : ℝ, 0 ≤ s → Generates (changeBasis ((s:ℂ) • A))

theorem Ready.good (h : Ready A) (hs : 0 ≤ s) : Good (exp (s • A)) := by
  refine ⟨?_,isUnit_exp _⟩
  rw [basis_exp,← Complex.coe_smul]
  exact (h s hs).exp

theorem Ready.add (ha : Ready A) (hb : Ready B) : Ready (A + B) := by
  intro s hs
  rw [smul_add,basis_add]
  exact (ha s hs).add (hb s hs)

theorem Ready.scale (ha : Ready A) (hs : 0 ≤ s) : Ready (s • A) := by
  intro r hr
  rw [← Complex.coe_smul,smul_smul,← Complex.ofReal_mul]
  exact ha _ (mul_nonneg hr hs)

def Lift (φ : Op X →L[ℂ] ℂ) (B : Op X) :=
  ∀ U V, Good U → Good V → ‖φ (U*V)‖ ≤ ‖φ (U*B*V)‖

theorem Lift.iter (h : Lift φ B) (ha : Good A) (hb : Good B) (n : ℕ) (hv : Good V) :
    ‖φ (A^n * V)‖ ≤ ‖φ ((A*B)^n * V)‖ := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    apply (h _ _ ((good_pow ha n).mul ha) hv).trans
    simpa only [mul_assoc] using ih ((ha.mul hb).mul hv)

theorem Lift.compare (h : Lift φ B) (ha : Good A) (hb : Good B) (n : ℕ) :
    ‖φ (A^n)‖ ≤ ‖φ ((A*B)^n)‖ := by
  simpa using h.iter ha hb n good_one

end XY.Square.Pin
