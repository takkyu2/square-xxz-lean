module

public import XXZ.WeldTrace

/-!
# Positive defects for the reversible strip and an exact completion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

structure Bundle (α I : Type) [Fintype α] [Fintype I] where
  S : Mat I
  M : α → α → Mat I
  R : α → Mat I
  herm : Sᴴ = S
  symm : ∀ a b, (M a b)ᴴ = M b a
  pos : ∀ x, (R x).PosSemidef

namespace Bundle

variable (p : Bundle α I)

def L (x : α) := p.S * p.R x * p.S

def step (x y : α) := p.M x y * p.S

def subtracted (x : α) := ∑ y, p.M x y * p.L y * p.M y x

def D (x : α) := p.R x - p.subtracted x

def m := ∑ x, trace (p.L x * p.D x)

def Ready := (∀ x, (p.D x).PosSemidef) ∧ 0 < p.m

def Z := (∑ x, trace (p.L x * p.R x)) + p.m

section
omit [DecidableEq I]

theorem posL (x) : (p.L x).PosSemidef := by
  simpa only [L,p.herm] using (p.pos x).mul_mul_conjTranspose_same p.S

theorem posZ (h : p.Ready) : 0 < p.Z :=
  add_pos_of_nonneg_of_pos
    (sum_nonneg fun x _ => SquareBand.Reflection.trace_nonneg (p.posL x) (p.pos x)) h.2

theorem defect_right (x) :
    ∑ y, p.step x y * p.R y * (p.step x y)ᴴ = p.subtracted x := by
  simp only [step,subtracted,conjTranspose_mul,p.herm,p.symm,L,Matrix.mul_assoc]

theorem defect_left (y) :
    ∑ x, (p.step x y)ᴴ * p.L x * p.step x y = p.S * p.subtracted y * p.S := by
  simp only [step,subtracted,conjTranspose_mul,p.herm,p.symm,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_assoc]

end

def A (x : α) := CFC.sqrt (p.D x)

def B (x : α) := (√p.m)⁻¹ • (p.A x * p.S)

theorem root (h : p.Ready) (x) : p.A x * (p.A x)ᴴ = p.D x := by
  rw [A, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (p.D x))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (h.1 x).nonneg

theorem root_symm (x) : (p.A x)ᴴ = p.A x :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq

theorem normB (h : p.Ready) (x) :
    p.m • ((p.B x)ᴴ * p.B x) = p.S * p.D x * p.S := by
  rw [B,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_smul,mul_assoc,← sq,inv_pow,sq_sqrt h.2.le,mul_inv_cancel₀ h.2.ne',
    one_smul,conjTranspose_mul,p.herm,← Matrix.mul_assoc,Matrix.mul_assoc p.S,← p.root h x,
    p.root_symm]

def target := ∑ y, p.B y * p.R y * (p.B y)ᴴ

theorem target_mass (h : p.Ready) : p.target.trace = 1 := by
  apply mul_left_cancel₀ h.2.ne'
  rw [mul_one,target,trace_sum,mul_sum]
  change _ = ∑ x, trace (p.L x * p.D x)
  refine sum_congr rfl fun x _ => ?_
  rw [trace_mul_comm,← smul_eq_mul,← trace_smul,
    ← Matrix.mul_assoc,← Matrix.smul_mul,normB p h,L]
  rw [Matrix.mul_assoc (p.S * p.D x),trace_mul_comm (p.S * p.D x)]
  simp only [Matrix.mul_assoc]

def inject (x : α) (z : I × I) := p.A x * unitAt z

def source (z : I × I) := ∑ x, (p.inject x z)ᴴ * p.L x * p.inject x z

theorem source_mass (h : p.Ready) : ∑ z, p.source z = p.m • (1 : Mat I) := by
  unfold source
  rw [sum_comm,m,Finset.sum_smul]
  refine sum_congr rfl fun x _ => ?_
  have e (z) : (p.inject x z)ᴴ * p.L x * p.inject x z =
      (unitAt z)ᴴ * ((p.A x)ᴴ * p.L x * p.A x) * unitAt z := by
    simp only [inject,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [e]
  rw [units_adj_sum,Matrix.mul_assoc,trace_mul_comm (p.A x)ᴴ,Matrix.mul_assoc,p.root h x]

end Bundle

end XY.Square.Weld
