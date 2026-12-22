module

public import XXZ.CoilExit

/-!
# Norm cost of arbitrary spin changes at a cut
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def changeBits (S : Finset X) (σ : Config X) : Config X :=
  fun i => if i ∈ S then !σ i else σ i

def kick (S : Finset X) : Op X :=
  Matrix.of fun σ τ => if changeBits S σ = τ then 1 else 0

omit [Fintype X] in
theorem twice (S : Finset X) (σ : Config X) : changeBits S (changeBits S σ) = σ := by
  ext i
  by_cases h : i ∈ S <;> simp [changeBits,h]

omit [Fintype X] in
theorem reverse (S : Finset X) (σ τ : Config X) :
    changeBits S σ = τ ↔ changeBits S τ = σ := by
  constructor <;> rintro rfl <;> exact twice _ _

theorem kick_unit (S : Finset X) : (kick S)ᴴ * kick S = 1 := by
  ext σ τ
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply,kick,Matrix.of_apply]
  rw [sum_eq_single (changeBits S σ)]
  · simp [twice]
  · intro x _ hx
    simp [mt (reverse S x σ).mp (Ne.symm hx)]
  simp

theorem kick_norm (S : Finset X) : ‖kick S‖ = 1 := by
  have hh : ‖kick S‖^2 = 1 := by
    rw [sq,← l2_opNorm_conjTranspose_mul_self,kick_unit,norm_one]
  nlinarith [norm_nonneg (kick S)]

def free (S : Finset X) : Op X := ∑ A ∈ S.powerset, kick A

theorem free_norm (S : Finset X) : ‖free S‖ ≤ (2:ℝ)^S.card := by
  refine (norm_sum_le ..).trans ?_
  simp [kick_norm]

end XY.Square.Canal
