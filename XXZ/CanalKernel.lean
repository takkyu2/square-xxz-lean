module

public import XXZ.CanalEntry

/-!
# Expanding the transfer matrix into nonnegative record weights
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

variable (d : Frame L)

theorem normal_entry (t K δ : ℝ) (σ τ : Config (Site L)) :
    (1 + (δ:ℂ) • (primary d t K + excess d t K)) σ τ =
      ((∑ l, normal d t K δ l σ τ : ℝ):ℂ) := by
  rw [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,Fintype.sum_option,Complex.ofReal_add]
  simp only [normal,primary,excess,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,skew_entry,extra_entry,← sum_add_distrib,Finset.mul_sum,Crown.mass,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_add]
  congr 1
  · split <;> simp
  refine sum_congr rfl fun m _ => ?_
  ring

theorem op_entry (t K δ : ℝ) (σ τ : Config (Site L)) :
    operator d t K δ σ τ =
      ((∑ l, Real.exp (δ * d.V σ) * normal d t K δ l σ τ : ℝ):ℂ) := by
  rw [operator,Frost.diag,← Matrix.diagonal_smul,Matrix.exp_diagonal,Matrix.diagonal_mul,
    normal_entry,← Finset.mul_sum,Complex.ofReal_mul,Pi.coe_exp,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.exp_eq_exp_ℂ]

theorem normal_nn (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (l : Letter L) (σ τ : Config (Site L)) : 0 ≤ normal d t K δ l σ τ := by
  cases l with
  | none => simp [normal]; split <;> norm_num
  | some m =>
    rw [normal,Crown.mass]
    have := Crown.rate_pos ht hk m
    split_ifs <;> positivity

end XY.Square.Canal
