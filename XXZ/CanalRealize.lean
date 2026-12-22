module

public import XXZ.CanalProfit

/-!
# Accounting for the colors not used in a flux test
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

variable (ho : 2 ∣ L+3) (D : Fin N → Gate L)

def Realized (δ : ℝ) (u : Story L N) (a : ℝ) :=
  ∃ A : Finset (Component u), A.card ≤ budget D u ∧
    ∃ j : (↥Aᶜ → Bool) → Film L N × Film L N, Function.Injective j ∧
      ∀ r, Accepts D u (j r).2 (j r).1 ∧ a ≤ profit ho D δ u (j r).2 (j r).1

theorem read (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (h : Realized ho D δ u a) :
    Crown.weight t K δ u * Real.exp a ≤
      ∑ w : Film L N, ∑ v : Film L N, filmValue D t K δ u w v := by
  obtain ⟨A,ha,j,hj,h⟩ := h
  let J := Equiv.prodCongr (paint ho) (paint ho) ∘ j
  have hi : Function.Injective J := Equiv.injective _ |>.comp hj
  let F := fun z : Film L N × Film L N => filmValue D t K δ u z.1 z.2
  rw [← Fintype.sum_prod_type F]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image J))
    fun z _ _ => filmValue_nn D ht hk hd u z.1 z.2)
  rw [sum_image hi.injOn]
  have hp := (Crown.price_pos ht hk hd u).le
  refine le_trans ?_ (sum_le_sum (fun r _ => le_trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h r).2) hp)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (budget D u)))
    (lower ho D ht hk hd (h r).1)))
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,Crown.weight]
  have hc : pieces u ≤ Aᶜ.card + budget D u := by
    rw [pieces,Nat.card_eq_fintype_card,Finset.card_compl]
    have := card_le_univ A
    omega
  convert mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hc)
    (mul_nonneg hp (Real.exp_pos a).le) using 1
  · ring
  rw [pow_add]
  ring

end XY.Square.Canal
