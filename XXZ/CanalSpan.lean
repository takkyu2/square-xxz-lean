module

public import XXZ.CanalKernel

/-!
# Vertical cuts at the time seam of a transition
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

structure Gate (L : ℕ) extends Frame L where
  slots : Finset (Site L)

variable (d : Gate L)

def costs (t K : ℝ) (P : ℝ) := Stable d.toFrame t K P

def span (t K δ : ℝ) := operator d.toFrame t K δ *
  ((2:ℂ)^d.slots.card • free d.slots)

def ticket (s : ℝ) := s + 2*d.slots.card

theorem span_norm (ht : ‖operator d.toFrame t K δ‖ ≤ Real.exp a) :
    ‖span d t K δ‖ ≤ Real.exp (ticket d a) := by
  unfold span ticket
  refine (norm_mul_le ..).trans ?_
  rw [norm_smul,norm_pow,Real.exp_add,mul_comm 2,Real.exp_nat_mul]
  have h : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h]
  refine mul_le_mul ht ?_ (by positivity) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (free_norm _) (by positivity : 0 ≤ (2:ℝ)^d.slots.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num)
    (by rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]; nlinarith [Real.add_one_le_exp 1]) _

def value (t K δ : ℝ) (l : Letter L) (σ ρ τ : Config (Site L)) : ℝ :=
  Real.exp (δ*d.V σ) * normal d.toFrame t K δ l σ ρ *
    (if Match d.slots ρ τ then (2:ℝ)^d.slots.card else 0)

theorem value_nn (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (l : Letter L) (σ ρ τ : Config (Site L)) :
    0 ≤ value d t K δ l σ ρ τ := by
  unfold value
  have := normal_nn d.toFrame ht hk hd l σ ρ
  split <;> positivity

theorem span_entry (t K δ : ℝ) (σ τ : Config (Site L)) :
    span d t K δ σ τ =
      ((∑ r : Letter L × Config (Site L), value d t K δ r.1 σ r.2 τ:ℝ):ℂ) := by
  rw [span,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [op_entry,Matrix.smul_apply,smul_eq_mul,free_entry]
  dsimp only [value]
  rw [← Finset.sum_mul,Complex.ofReal_mul]
  split <;> simp

end XY.Square.Canal
