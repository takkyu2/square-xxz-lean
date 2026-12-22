module

public import XXZ.FacetTag

/-!
# Combining two sorts of exceptional blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I J : Type} [Fintype X] {Z s r q : ℝ} {w : X → ℝ} {E : I → X → Prop}

variable {G : I → X → Prop}

theorem event_union (hw : ∀ x, 0 ≤ w x) (p q : X → Prop) :
    event w (fun x => p x ∨ q x) ≤ event w p + event w q := by
  simp only [event,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp,hq,hw]

theorem Rare.either (he : Rare w Z s E) (hg : Rare w Z s G)
    (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (hs : 0 ≤ s) :
    Rare w Z (s/2 - 2*Real.log 2) (fun i x => E i x ∨ G i x) := by
  intro A
  by_cases ha : A = ∅
  · simpa [ha] using he ∅
  have hu (P : I → X → Prop) (hp : Rare w Z s P) :
      event w (fun x => (A.card:ℝ)/2 ≤ num A P x) ≤
        Z * 2^A.card * Real.exp (-(s*(A.card/2))) := by
    refine (event_test (r:=s*(A.card/2)) hw _ (fun x => s * num A P x)
      (fun _ h => mul_le_mul_of_nonneg_left h hs)).trans ?_
    exact mul_le_mul_of_nonneg_right (hp.exponential hz hs _) (Real.exp_pos _).le
  have h (x : X) (hx : ∀ i ∈ A, E i x ∨ G i x) :
      (A.card:ℝ)/2 ≤ num A E x ∨ (A.card:ℝ)/2 ≤ num A G x := by
    have hr : (A.card:ℝ) ≤ num A E x + num A G x := by
      rw [num,num,← sum_add_distrib]
      have hco : (A.card:ℝ) = ∑ _ ∈ A, (1:ℝ) := by simp
      rw [hco]
      apply sum_le_sum
      intro i hi
      rcases hx i hi with k|k <;> simp [k] <;> split <;> norm_num
    by_contra! h
    linarith
  refine (event_mono hw h).trans ((event_union hw _ _).trans
    ((add_le_add (hu E he) (hu G hg)).trans ?_))
  have hcard : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ha)
  rw [← two_mul,
    show (2:ℝ)^A.card = Real.exp (A.card * Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  calc
    _ = Z * Real.exp (Real.log 2+A.card*Real.log 2+ -(s*(A.card/2))) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])) hz

end XY.Square.Facet
