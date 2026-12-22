module

public import XXZ.HarborStops

/-!
# Counting misses and bad root cells only once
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

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {k : I → J} {x : I → p.Blocks}
  {R : b.Blocks → Story L N → Prop} {A : Tags p} {m e : ℝ}

def useful (A : Tags p) (R : b.Blocks → Story L N → Prop) (m e : ℝ)
    (j : p.Blocks) (u : Story L N) (i : b.Blocks) :=
  Shines m e A j u ∧ ¬Miss b R u (A u j) i

theorem useful_size (T : Finset b.Blocks) (u : Story L N) (j : p.Blocks) :
    (T.card:ℝ) ≤ (T.filter (useful A R m e j u)).card + losses b R u (A u j) T +
      T.card * (if fault m e A j u then 1 else 0) := by
  by_cases hf : fault m e A j u
  · rw [ite_eq_left hf,mul_one]
    exact le_add_of_nonneg_left (add_nonneg (by positivity) (losses_nn ..))
  have hh : Shines m e A j u := not_not.mp hf
  rw [ite_eq_right hf,mul_zero,add_zero]
  unfold losses
  rw [← sum_boole (s:=T),← sum_add_distrib]
  rw [show (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) by simp]
  exact sum_le_sum fun _ _ => by split <;> split <;> norm_num; simp_all [useful]

end XY.Square.Harbor
