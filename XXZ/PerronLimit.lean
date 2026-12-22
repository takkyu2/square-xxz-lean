module

public import XXZ.PerronExponential
public import XXZ.PerronCast

/-!
# Full trace limits for real nonsymmetric fields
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

structure Leader (A : Matrix I I ℝ) (x : ℝ) (l r : I → ℝ) : Prop extends Rays A x l r where
  approach : ∃ a : ℝ, 0 < a ∧
    Tendsto (fun n : ℕ => (a^n)⁻¹ • exp A ^ n) atTop (𝓝 (vecMulVec r l))

theorem leader [Nonempty I] (h : Positive (exp A)) : ∃ x l r, Leader A x l r := by
  obtain ⟨x,l,r,a,ha,hr,hp⟩ := exp_rays h
  exact ⟨x,l,r,hr,a,ha,hp⟩

def traceRatio (A B : Matrix I I ℂ) (n : ℕ) :=
  ((exp A ^ n) * B).trace / (exp A ^ n).trace

omit [DecidableEq I] in
theorem outer_trace (l r : I → ℝ) : (vecMulVec r l).trace = l ⬝ᵥ r := by
  rw [dotProduct_comm]
  rfl

omit [DecidableEq I] in
theorem outer_insert (l r : I → ℝ) (B : Matrix I I ℝ) :
    (vecMulVec r l * B).trace = avg l r B := by
  rw [vecMulVec_mul,outer_trace,avg,dotProduct_mulVec]

theorem Leader.traces (h : Leader A x l r) (B : Matrix I I ℝ) :
    Tendsto (traceRatio (embed A) (embed B)) atTop (𝓝 (avg l r B : ℂ)) := by
  obtain ⟨a,ha,he⟩ := h.approach
  have ht : Continuous (Matrix.trace : Matrix I I ℝ → ℝ) :=
    (traceLinearMap I ℝ ℝ).continuous_of_finiteDimensional
  have hv := (ht.continuousAt.tendsto.comp (he.mul_const B))
  have hu := (ht.continuousAt.tendsto.comp he)
  rw [outer_insert] at hv
  rw [outer_trace,h.unit] at hu
  have hd := hv.div hu one_ne_zero
  rw [div_one] at hd
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hd).congr ?_
  intro n
  simp only [Function.comp_apply,Pi.div_apply,Matrix.smul_mul,trace_smul,smul_eq_mul,traceRatio,
    ← embed_exp,← map_pow,← map_mul,embed_trace,← Complex.ofReal_div]
  rw [mul_div_mul_left _ _ (by positivity : (a^n)⁻¹ ≠ 0)]

end XY.Square.Perron
