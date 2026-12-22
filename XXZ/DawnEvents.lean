module

public import XXZ.DawnInspect

/-!
# Union bounds for lists encoded one index per outer cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

theorem events (hw : ∀ x, 0 ≤ w x) {E : X → Prop} {F : J → X → Prop}
    (hh : ∀ x, E x → ∃ j, F j x) (hb : ∀ j, event w (F j) ≤ a) :
    event w E ≤ Fintype.card J * a := by
  refine le_trans ?_ (show (∑ j, event w (F j)) ≤ Fintype.card J * a from
    (sum_le_sum fun j _ => hb j).trans (by simp))
  rw [event]
  simp only [event]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (j : J) (_ : j ∈ (univ : Finset J)) :
      0 ≤ if F j x then w x else 0 := by split <;> simp [hw]
  split
  · rename_i he
    obtain ⟨j,hj⟩ := hh x he
    simpa only [ite_eq_left hj] using single_le_sum hn (mem_univ j)
  exact sum_nonneg hn

theorem menu [Nonempty J] (hw : ∀ x, 0 ≤ w x) {E : X → Prop}
    {F : (I → J) → X → Prop} (hh : ∀ x, E x → ∃ j, F j x)
    (hb : ∀ j, event w (F j) ≤ Z * Real.exp s) :
    event w E ≤ Z * Real.exp (Fintype.card I * Real.log (Fintype.card J) + s) := by
  refine (events hw hh hb).trans (le_of_eq ?_)
  rw [Fintype.card_fun,Nat.cast_pow,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
  ring

end XY.Square.Dawn
