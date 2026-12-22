module

public import XXZ.FacetSample

/-!
# Joint event bounds and exponential moments without any independence hypothesis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I J : Type} [Fintype X] {Z s r q : ℝ} {w : X → ℝ} {E : I → X → Prop}

def Rare (w : X → ℝ) (Z s : ℝ) (E : I → X → Prop) :=
  ∀ A : Finset I, event w (fun x => ∀ i ∈ A, E i x) ≤ Z * Real.exp (-(s*A.card))

theorem event_mono {p q : X → Prop} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, p x → q x) :
    event w p ≤ event w q := by
  apply sum_le_sum
  intro x _
  by_cases hp : p x
  · rw [ite_eq_left hp,ite_eq_left (h x hp)]
  rw [ite_eq_right hp]
  split
  · exact hw x
  exact le_rfl

def num (A : Finset I) (E : I → X → Prop) (x : X) : ℝ :=
  ∑ i ∈ A, if E i x then 1 else 0

omit [Fintype X] in
theorem all_num (A : Finset I) (x : X) (h : ∀ i ∈ A, E i x) :
    num A E x = A.card := by
  rw [num,sum_congr (s₂:=A) (g:=fun _ => (1:ℝ)) rfl (fun i hi => ite_eq_left (h i hi))]
  simp

omit [Fintype X] in
theorem num_exp (A : Finset I) (x : X) (s : ℝ) (E : I → X → Prop) :
    Real.exp (s * num A E x) =
      ∑ B ∈ A.powerset, if ∀ i ∈ B, E i x then (Real.exp s-1)^B.card else 0 := by
  let f := fun i => if E i x then Real.exp s-1 else 0
  rw [num,Finset.mul_sum,Real.exp_sum]
  have h (i : I) : Real.exp (s * if E i x then 1 else 0) = 1 + f i := by
    by_cases he : E i x <;> simp [he,f]
  simp_rw [h]
  rw [prod_one_add]
  refine sum_congr rfl fun B _ => ?_
  by_cases he : ∀ i ∈ B, E i x
  · rw [ite_eq_left he,← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_left (he i hi)
  rw [ite_eq_right he]
  obtain ⟨i,hi,hf⟩ := by simpa using he
  exact prod_eq_zero hi (ite_eq_right hf)

end XY.Square.Facet
