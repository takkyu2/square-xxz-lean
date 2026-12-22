module

public import XXZ.HarborCut

/-!
# Marginal cost of erasing one letter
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

variable {D : Mask L N}

omit [NeZero N] in
theorem mass_nn {W : Story L N → ℝ} (hw : ∀ x, 0 ≤ W x) (E : Story L N → Prop) :
    0 ≤ event W E := sum_nonneg fun _ _ => by split <;> simp [hw]

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

theorem rub_step (E : Story L N → Prop) (z : Atom L N) :
    event (Crown.weight t K δ) (E ∘ rub (insert z D)) ≤ Real.exp (costAt t K δ z) *
      event (Crown.weight t K δ) (E ∘ rub D) := by
  rcases z with ⟨j,m⟩
  let G := E ∘ rub (insert (j,m) D)
  let F := E ∘ rub D
  let W := Crown.weight t K δ (L:=L) (n:=N)
  have hw (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk hd u).le
  have hx (u : Story L N) (h : G u) : F u ∨ cut G j (some m) u := by
    by_cases he : u j = some m
    · exact Or.inr ⟨h,he⟩
    left; simpa only [G,F,Function.comp_apply,rub_insert,ite_eq_right he] using h
  have hh : event W (cut G j (some m)) ≤ costAt t K δ (j,m) * event W (cut F j none) := by
    apply up ht hk hd
    intro u hu he
    simp only [G,F,Function.comp_apply,rub_insert,change_self,ite_true] at he ⊢
    simpa [change,← hu] using he
  have hn : 0 ≤ costAt t K δ (j,m) := by
    have := rate_pos ht hk m
    unfold costAt
    positivity
  have hr := event_mono hw (show ∀ u, cut F j none u → F u from fun _ h => h.1)
  refine (event_mono hw hx).trans ((event_union hw _ _).trans ?_)
  refine (add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_left hr hn))).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _) (mass_nn hw _)

end XY.Square.Harbor
