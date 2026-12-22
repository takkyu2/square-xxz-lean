module

public import XXZ.WallStep

/-!
# A trace estimate without a projection onto one charge sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

open scoped ComplexOrder

variable {q : ℝ}

theorem single_return (ht : 0 < t) (hk : 0 < K/2) (hq : K/2 * Fintype.card (Edge L) ≤ q)
    (n : ℕ) (σ : Config (Site L)) :
    (((physical t K q L)^n) σ σ).re ≤ (((enlarged t K q L)^n) (walls σ) (walls σ)).re := by
  let y (G : Index (Edge L)) : ℂ := if G = walls σ then 1 else 0
  have he := congrFun (inter_power t K q n y) σ
  rw [link_apply,mulVec_apply,mulVec_apply] at he
  simp only [dotProduct,row_apply,link_apply,y,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at he
  rw [← he,Complex.re_sum]
  simpa using single_le_sum (f := fun τ => (if walls τ = walls σ then
      (((physical t K q L)^n) σ τ) else 0).re)
    (fun τ _ => by
      split
      · exact ((good_physical ht hk hq).pow n σ τ).1
      · simp) (mem_univ σ)

theorem sum_wall (f : Index (Edge L) → ℝ) (hp : ∀ F, 0 ≤ f F) :
    ∑ σ, f (walls σ) ≤ 2 * ∑ F, f F := by
  have he (σ : Config (Site L)) :
      f (walls σ) = ∑ F, if walls σ = F then f F else 0 := by simp
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro F _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity F) (hp F)

theorem spin_trace (ht : 0 < t) (hk : 0 < K/2) (hq : K/2 * Fintype.card (Edge L) ≤ q)
    (n : ℕ) :
    ((physical t K q L)^n).trace.re ≤ 2 * ((enlarged t K q L)^n).trace.re := by
  simp only [Matrix.trace,Complex.re_sum,diag_apply]
  refine (sum_le_sum (fun σ _ => single_return ht hk hq n σ)).trans ?_
  exact sum_wall (fun F => (((enlarged t K q L)^n) F F).re)
    (fun F => ((good_enlarged ht hk hq).pow n F F).1)

theorem trace_conjugate {I : Type} [Fintype I] [DecidableEq I] (U A : Mat I) (n : ℕ) :
    ((changeBase U A)^n).trace = (A^n).trace := by
  have hx : exp (-U) * exp U = 1 := by simpa using cancel (-U)
  have he : (changeBase U A)^n = exp U * A^n * exp (-U) := by
    induction n with
    | zero => simp [cancel]
    | succ n ih =>
      rw [pow_succ,ih,changeBase,pow_succ,← mul_assoc,← mul_assoc,mul_assoc _ (exp (-U)),
        hx,mul_one,mul_assoc (exp U)]
  rw [he,trace_mul_cycle,hx,one_mul]

end XY.Square.Walls
