module

public import XXZ.BayCount

/-!
# Total cost of specifying a field with sparse defects
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

omit [Fintype X] in
theorem selections (S : Finset X) (ha : 0 ≤ a) :
    ∑ H ∈ S.powerset, a^H.card ≤ Real.exp (a*S.card) := by
  have he : ∑ H ∈ S.powerset, a^H.card = ∏ _ ∈ S, (1+a) := by
    rw [prod_one_add]
    simp
  rw [he,prod_const,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) _

theorem room (s : Tower k p q) (V : Finset q.Blocks)
    (h : 8*Real.exp (-a)*8^k ≤ 1) :
    ∑ H ∈ (domain s V).powerset, (8*Real.exp (-a))^H.card ≤ Real.exp V.card := by
  refine (selections _ (by positivity)).trans (Real.exp_le_exp.mpr ?_)
  rw [domain_size]
  push_cast
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) h

theorem sum_bound (s : Tower k p q) (V : Finset q.Blocks)
    (h : 8*Real.exp (-a)*8^k ≤ 1) :
    ∑ H ∈ (domain s V).powerset, ∑ _ ∈ fields p (Shore.inside s V) H,
      Real.exp (-a*H.card) ≤ Real.exp (2*V.card) := by
  rw [two_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (room s V h) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun H _ => ?_
  rw [sum_const,nsmul_eq_mul,mul_comm (-a),Real.exp_nat_mul,mul_pow,
    ← mul_assoc,show Real.exp (V.card:ℝ) = Real.exp 1 ^ V.card by rw [← Real.exp_nat_mul, mul_one]]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (field_count s V H)).trans
    (by push_cast; gcongr; linarith [Real.add_one_le_exp 1])) (by positivity)

end XY.Square.Bay
