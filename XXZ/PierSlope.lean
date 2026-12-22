module

public import XXZ.PierNorm

/-!
# The scaled transfer derivative in the algebra of continuous maps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
local notation "𝓑" => C(Ω, Op X)

def tilted (D A : 𝓑) (x : ℝ) := exp (x • D) * (1 + x • A)

theorem flat (D A : 𝓑) : tilted D A 0 = 1 := by
  unfold tilted
  rw [zero_smul ℝ D,zero_smul ℝ A,exp_zero,add_zero,one_mul]

theorem diff (D A : 𝓑) : HasDerivAt (tilted D A) (D+A) 0 := by
  let +nondep : NormedAlgebra ℚ 𝓑 := .restrictScalars ℚ ℝ 𝓑
  have h := hasDerivAt_exp_smul_const D (0:ℝ)
  rw [zero_smul ℝ D,exp_zero,one_mul] at h
  have h' := (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add (1:𝓑))
  rw [one_smul ℝ A] at h'
  have hh := h.mul h'
  rw [zero_smul ℝ A,zero_smul ℝ D,exp_zero,add_zero,mul_one,one_mul] at hh
  exact hh

end XY.Square.Pier
