module

public import XXZ.FacetRare

/-!
# Exponential bound on counts of local events
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I J : Type} [Fintype X] {Z s r q : ℝ} {w : X → ℝ} {E : I → X → Prop}

theorem Rare.exponential (he : Rare w Z s E) (hz : 0 ≤ Z) (hs : 0 ≤ s) (A : Finset I) :
    ∑ x, w x * Real.exp (s * num A E x) ≤ Z * 2^A.card := by
  simp_rw [num_exp,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ A.powerset, Z := by
      refine sum_le_sum fun B _ => ?_
      have h : 0 ≤ Real.exp s-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
      have h' : (Real.exp s-1)^B.card ≤ Real.exp (s*B.card) := by
        rw [mul_comm s,Real.exp_nat_mul]
        exact pow_le_pow_left₀ h (by linarith) _
      calc
        _ = event w (fun x => ∀ i ∈ B, E i x) * (Real.exp s-1)^B.card := by
          simp only [event,Finset.sum_mul,mul_ite,ite_mul,zero_mul,mul_zero]
        _ ≤ Z * Real.exp (-(s*B.card)) * Real.exp (s*B.card) :=
          mul_le_mul (he B) h' (pow_nonneg h _) (by positivity)
        _ = _ := by rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    _ = _ := by simp [mul_comm]

theorem Rare.restrict (he : Rare w Z s E) (hw : ∀ x, 0 ≤ w x)
    (hz : 0 ≤ Z) (hs : r ≤ s) {G : I → X → Prop} (hg : ∀ i x, G i x → E i x) :
    Rare w Z r G := by
  intro A
  refine (event_mono hw (fun x ha i hi => hg i x (ha i hi))).trans ((he A).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hs (by positivity)))) hz

theorem event_test (hw : ∀ x, 0 ≤ w x) (p : X → Prop) (f : X → ℝ)
    (hf : ∀ x, p x → r ≤ f x) :
    event w p ≤ (∑ x, w x * Real.exp (f x)) * Real.exp (-r) := by
  rw [event,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc,← Real.exp_add]
  split
  · rename_i h
    exact le_mul_of_one_le_right (hw x) (Real.one_le_exp_iff.mpr (by linarith [hf x h]))
  exact mul_nonneg (hw x) (Real.exp_pos _).le

end XY.Square.Facet
