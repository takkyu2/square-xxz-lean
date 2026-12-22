module

public import XXZ.HarborShift

/-!
# Comparison of the retained law with the original law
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

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

theorem rub_cost (E : Story L N → Prop) (D : Mask L N) :
    event (Crown.weight t K δ) (E ∘ rub D) ≤
      Real.exp (fee t K δ D) * event (Crown.weight t K δ) E := by
  induction D using Finset.induction_on with
  | empty => simp [fee,rub_nil,Function.comp_def]
  | @insert z S hz ih =>
    rw [fee,sum_insert hz,Real.exp_add,mul_assoc]
    exact (rub_step ht hk hd E z).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem rub_at (v : Story L N) (D : Mask L N) :
    event (Crown.weight t K δ) (fun u => rub D u = v) ≤
      Real.exp (fee t K δ D) * Crown.weight t K δ v := by
  have h := rub_cost ht hk hd (fun w => w = v) D
  rw [show event (Crown.weight t K δ) (fun w => w = v) = Crown.weight t K δ v by
    rw [event,sum_eq_single v]
    · exact ite_eq_left rfl
    · exact fun x _ hx => ite_eq_right hx
    exact fun hn => (hn (mem_univ _)).elim] at h
  exact h

end XY.Square.Harbor
