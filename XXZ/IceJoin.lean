module

public import XXZ.IceLabel

/-!
# A finite union of exceptional tests with no independence assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {E : J → I → X → Prop} {H : I → X → Prop}

omit [Fintype I] [Fintype X] in
theorem count_cover (A : Finset I) (x : X) (h : ∀ i ∈ A, ∃ j, E j i x) :
    (A.card:ℝ) ≤ ∑ j, num A (E j) x := by
  rw [show (A.card:ℝ) = ∑ _ ∈ A, (1:ℝ) by simp]
  unfold num
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,hj⟩ := h i hi
  refine le_trans ?_ (single_le_sum (fun k _ => by split <;> norm_num) (mem_univ j))
  simp [hj]

omit [Fintype I] in
theorem cover [Nonempty J] (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (hs : 0 ≤ s)
    (h : ∀ j, Rare w Z s (E j)) (hh : ∀ i x, H i x → ∃ j, E j i x) :
    Rare w Z (s/Fintype.card J - Real.log 2) H := by
  intro A
  have hc (j : J) : Cost w Z (A.card*Real.log 2) (fun x => s*num A (E j) x) := by
    unfold Cost
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    exact (h j).exponential hz hs A
  have hu := Sleet.blend hw hc
  have he : -((s/Fintype.card J-Real.log 2)*A.card) =
      A.card*Real.log 2-s*A.card/Fintype.card J := by ring
  rw [he]
  refine hu.tail hw _ fun x hx => ?_
  rw [uniform,← Finset.mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (count_cover (E:=E) A x (fun i hi => hh i x (hx i hi))) hs) (by positivity)

end XY.Square.Ice
