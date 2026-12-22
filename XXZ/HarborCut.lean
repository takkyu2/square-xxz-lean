module

public import XXZ.HarborErase

/-!
# Insertion bounds with different events on the two slices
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

def cut (E : Story L N → Prop) (i : Fin N) (l : Letter L) (u : Story L N) :=
  E u ∧ u i = l

variable {W : Story L N → ℝ}

omit [NeZero N] in
theorem cut_eq (W : Story L N → ℝ) (E : Story L N → Prop) (i : Fin N) (l : Letter L) :
    event W (cut E i l) = ∑ u ∈ Crown.sector i l, if E u then W u else 0 := by
  simp only [event,cut,Crown.sector,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases he : E u <;> simp [he]

omit [NeZero N] in
theorem cut_sum (W : Story L N → ℝ) (E : Story L N → Prop) (i : Fin N) :
    event W E = event W (cut E i none) + ∑ m : Record L, event W (cut E i (some m)) := by
  simp only [cut_eq]
  exact (sum_by_time (fun u => if E u then W u else 0) i).trans (Fintype.sum_option _)

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

theorem up (h : ∀ u, u i = none → E (change u i (some m)) → F u) :
    event (Crown.weight t K δ) (cut E i (some m)) ≤
      2*(δ*rate t K m) * event (Crown.weight t K δ) (cut F i none) := by
  rw [cut_eq,cut_eq,← Crown.sector_sum _ i none (some m),Finset.mul_sum]
  apply sum_le_sum
  intro u hu
  have hi := (mem_filter.mp hu).2
  by_cases he : E (change u i (some m))
  · rw [ite_eq_left he,ite_eq_left (h u hi he)]
    exact (insert_weight ht hk hd hi (change_self ..) (fun j hj => (change_other hj _).symm)).2
  rw [ite_eq_right he]
  have hm := rate_pos ht hk m
  have hw := Crown.weight_pos ht hk hd u
  split <;> positivity

theorem down (h : ∀ u, u i = none → E u → F (change u i (some m))) :
    δ*rate t K m/2 * event (Crown.weight t K δ) (cut E i none) ≤
      event (Crown.weight t K δ) (cut F i (some m)) := by
  rw [cut_eq,cut_eq,← Crown.sector_sum _ i none (some m),Finset.mul_sum]
  apply sum_le_sum
  intro u hu
  have hi := (mem_filter.mp hu).2
  by_cases he : E u
  · rw [ite_eq_left he,ite_eq_left (h u hi he)]
    exact (insert_weight ht hk hd hi (change_self ..) (fun j hj => (change_other hj _).symm)).1
  rw [ite_eq_right he,mul_zero]
  split
  · exact (Crown.weight_pos ht hk hd _).le
  exact le_rfl

end XY.Square.Harbor
