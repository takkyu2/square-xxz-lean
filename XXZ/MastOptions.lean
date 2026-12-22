module

public import XXZ.MastSize

/-!
# Charging all sets of at most one candidate per witness
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

omit [Fintype X] in
theorem option_count (S : Finset X) (n : ℕ) (ha : 0 ≤ a) :
    (((S.powerset.filter fun T => T.card ≤ n).card:ℝ)) ≤
      Real.exp (a*n + Real.exp (-a)*S.card) := by
  let C := S.powerset.filter fun T => T.card ≤ n
  rw [Real.exp_add,← div_le_iff₀' (Real.exp_pos _)]
  have he : (C.card:ℝ)/Real.exp (a*n) = ∑ _ ∈ C, Real.exp (-a)^n := by
    rw [sum_const,nsmul_eq_mul,← Real.exp_nat_mul,mul_neg,Real.exp_neg,mul_comm (n:ℝ),div_eq_mul_inv]
  rw [he]
  refine le_trans (sum_le_sum (s:=C) (g:=fun T => Real.exp (-a)^T.card)
    (fun T ht => pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) (mem_filter.mp ht).2)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (Bay.selections S (Real.exp_pos _).le)

def fee (R : ℕ) := price R+1+rate

theorem all_options (hf : Dawn.free M.r A) (hr : 1 ≤ (M.R:ℝ)) :
    ∑ u, M.weight u * (options M A u).card ≤ M.norm*Real.exp (fee M.R*A.card) := by
  have hh : 0 ≤ price M.R := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr))
  have he := mul_le_mul_of_nonneg_right (mean_cost hf hr)
    (Real.exp_pos ((price M.R+1)*A.card)).le
  rw [Finset.sum_mul,mul_assoc,← Real.exp_add,← add_mul,
    add_comm rate,← fee] at he
  refine le_trans (sum_le_sum ?_) he
  intro u _
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((option_count (names M A u) A.card hh).trans
    (Real.exp_le_exp.mpr (by linarith only [names_fee hr A u]))) (M.hw u)

end XY.Square.Mast
