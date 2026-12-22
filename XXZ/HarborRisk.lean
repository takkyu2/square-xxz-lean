module

public import XXZ.HarborGroup

/-!
# The marginal penalty for an insufficient number of usable cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {x : I → p.Blocks}
  {R : b.Blocks → Story L N → Prop} {A : Tags p} {m e : ℝ} {W : Story L N → ℝ}

theorem deficit_cost [Nonempty I] [Nonempty J] (hw : ∀ u, 0 ≤ W u) (hz : 0 ≤ Z)
    (hl : 1 ≤ l) (ha : 20000 ≤ a) (ht : Dawn.Test R W Z a B l A) (hv : Dawn.Separate p x)
    (hh : Real.log (Fintype.card J) ≤ 4096*((l:ℝ)-1))
    (hf : Rare W Z (500*l) (fault m e A)) :
    event W (deficit B A R m e x l) ≤ Z * Real.exp (-(100*((Fintype.card I:ℝ)*l/2))) := by
  let n : ℝ := Fintype.card I
  have hp : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have he := count_cost hz (by positivity) (Region.rename hw hf hv.inj)
  have hy : event W (fun u => n/4 ≤ num univ (fun i => fault m e A (x i)) u) ≤
      Z * Real.exp (-(100*n*l)) := by
    refine (he.tail hw (s:=500*l*(n/4)) _ fun u hu =>
      mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    change Z * Real.exp (n-_) ≤ _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hz
  refine (event_union hw _ _).trans ((add_le_add (risk_bound hw hz hl ha ht hv hh) hy).trans ?_)
  rw [← two_mul,mul_left_comm,← Real.exp_log (show (0:ℝ)<2 by norm_num)]
  rw [← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hz
  rw [Real.exp_le_exp]
  change Real.log 2 + -(100*n*l) ≤ -(100*(n*l / Real.exp (Real.log 2)))
  rw [Real.exp_log (by norm_num)]
  nlinarith [one_le_mul_of_one_le_of_one_le hn hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end XY.Square.Harbor
