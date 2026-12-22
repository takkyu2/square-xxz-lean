module

public import XXZ.PerronPaths

/-!
# Embedding real transfer matrices into complex matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Perron

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] {A B C D P Q : Matrix I I ℝ} {v w l r u : I → ℝ}
  {a b c d e h s t ε δ x y : ℝ} {i j : I} {m n : ℕ}
variable [DecidableEq I]

def embed : Matrix I I ℝ →+* Matrix I I ℂ := Complex.ofRealHom.mapMatrix

theorem embed_apply (A : Matrix I I ℝ) (i j : I) : embed A i j = (A i j:ℂ) := rfl

theorem embed_inj : Function.Injective (embed (I:=I)) := by
  intro A B h
  exact Matrix.ext fun i j => Complex.ofReal_injective (congrArg (fun M => M i j) h)

theorem embed_smul (x : ℝ) (A : Matrix I I ℝ) : embed (x • A) = (x:ℂ) • embed A := by
  ext i j
  exact Complex.ofReal_mul ..

theorem embed_cont : Continuous (embed (I:=I)) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp (continuous_apply_apply i j)

theorem embed_exp (A : Matrix I I ℝ) : embed (exp A) = exp (embed A) :=
  map_exp embed embed_cont _

theorem embed_trace (A : Matrix I I ℝ) : (embed A).trace = (A.trace:ℂ) := by
  simp only [trace,diag_apply,embed_apply,Complex.ofReal_sum]

def lift (r : I → ℝ) := fun i => (r i:ℂ)

theorem lift_col (A : Matrix I I ℝ) (r : I → ℝ) :
    embed A *ᵥ lift r = lift (A *ᵥ r) := by
  funext i
  simp [lift,mulVec,dotProduct,embed_apply,Complex.ofReal_sum]

omit [DecidableEq I] in
theorem lift_dot (l r : I → ℝ) : lift l ⬝ᵥ lift r = (l ⬝ᵥ r:ℝ) := by
  simp [lift,dotProduct,Complex.ofReal_sum]

theorem lift_eigen (A : Matrix I I ℝ) (v : I → ℝ) :
    lift v ⬝ᵥ embed A *ᵥ lift v = (v ⬝ᵥ A *ᵥ v:ℝ) := by
  rw [lift_col,lift_dot]

end XY.Square.Perron
