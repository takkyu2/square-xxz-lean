module

public import XXZ.HarborCost

/-!
# A one-position insertion bound under decreasing constraints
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

/-- Deleting at this position preserves the event. Inserting the requested
letter into an idle position does too. -/
def AllowedAt (E : Story L N → Prop) (i : Fin N) (m : Record L) : Prop :=
  (∀ u, u i = none → E u → E (change u i (some m))) ∧
  (∀ u, u i = none → ∀ k, E (change u i (some k)) → E u)

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
include ht hk hd hs

theorem idle (h : AllowedAt E i m) :
    event (Crown.weight t K δ) E ≤ 2 * event (Crown.weight t K δ) (cut E i none) := by
  rw [cut_sum _ E i,two_mul]
  apply add_le_add_right
  refine (sum_le_sum fun k _ => up ht hk hd (i:=i) (m:=k) (E:=E) (F:=E)
    (fun u hu => h.2 u hu k)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mass_nn (fun u => (Crown.weight_pos ht hk hd u).le) _) hs

theorem vacant (h : AllowedAt E i m) :
    event (Crown.weight t K δ) (fun u => E u ∧ u i ≠ some m) ≤
      Real.exp (-(δ*rate t K m/4)) * event (Crown.weight t K δ) E := by
  let W := Crown.weight (L:=L) (n:=N) t K δ
  have hw (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk hd u).le
  have he : event W (fun u => E u ∧ u i ≠ some m) + event W (cut E i (some m)) =
      event W E := by
    simp only [event,cut,← sum_add_distrib]
    exact sum_congr rfl fun u _ => by by_cases hn : u i = some m <;> simp [hn]
  have hp := mul_pos hd (rate_pos ht hk m)
  have hh := mul_le_mul_of_nonneg_left (idle ht hk hd hs h) hp.le
  have hb := down ht hk hd h.1
  have hr := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(δ*rate t K m/4))) (mass_nn hw E)
  unfold W at *
  linarith only [he,hh,hb,hr]

end XY.Square.Harbor
