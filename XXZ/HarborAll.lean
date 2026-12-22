module

public import XXZ.HarborMiss

/-!
# Simultaneous failures with overlapping time intervals at distinct locations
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

variable {M : ℕ} {S : Finset I} {P : I → ListOf L N}

omit [Fintype I] in
theorem all_fail (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hf : ∀ i ∈ S, feasible t K δ a v M (P i))
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (used (P i)) (used (P j)))
    (h : ∀ i ∈ S, allow v E (P i)) :
    event (Crown.weight t K δ) (fun u => E u ∧ ∀ i ∈ S, ¬good (P i) u) ≤
      Real.exp (-(gain a^M*S.card)) * event (Crown.weight t K δ) E := by
  induction S using Finset.induction_on generalizing E with
  | empty => simp
  | @insert j S hj ih =>
    have he := miss_bound ht hk hd hs ha (hf _ (mem_insert_self ..)) (h _ (mem_insert_self ..))
    let F := fun u => E u ∧ ¬good (P j) u
    have hv (i : I) (hi : i ∈ S) : allow v F (P i) :=
      allow_fail (hr _ (mem_insert_of_mem hi) _ (mem_insert_self ..)
        (fun he => hj (he ▸ hi))) (h _ (mem_insert_of_mem hi))
    have hh := ih (fun i hi => hf _ (mem_insert_of_mem hi))
      (fun i hi k hk => hr _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hk)) hv
    have hw : (fun u => E u ∧ ∀ i ∈ insert j S, ¬good (P i) u) =
        (fun u => F u ∧ ∀ i ∈ S, ¬good (P i) u) := by
      funext u
      simp only [F,forall_mem_insert,and_assoc]
    rw [hw,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,mul_add,mul_one,neg_add,
      Real.exp_add,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

end XY.Square.Harbor
