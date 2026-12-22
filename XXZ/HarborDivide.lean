module

public import XXZ.HarborAdaptive

/-!
# Comparison inequalities by fibers of a finite map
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

variable {Y : Type} [Fintype Y]

theorem divide (w : X → ℝ) (d : X → Y) (P : X → Prop) :
    event w P = ∑ y : Y, event w (fun x => d x = y ∧ P x) := by
  simp only [event]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (d x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  exact fun hn => (hn (mem_univ _)).elim

theorem shift (hw : ∀ x, 0 ≤ w x) (d : X → Y) (P : Y → Prop) {W : Y → ℝ}
    (hh : ∀ v, P v → event w (fun x => d x = v) ≤ a * W v) :
    event w (fun x => P (d x)) ≤ a * event W P := by
  rw [divide w d]
  conv_rhs => rw [event,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases hp : P v
  · rw [ite_eq_left hp]
    exact (event_mono hw (fun _ hx => hx.1)).trans (hh v hp)
  rw [ite_eq_right hp,mul_zero]
  have he (x : X) : ¬(d x = v ∧ P (d x)) := fun h => hp (h.1 ▸ h.2)
  simp [event,he]

theorem relative (d : X → Y) (P : X → Prop)
    (hh : ∀ v, (∃ x, d x = v ∧ P x) → event w (fun x => d x = v ∧ P x) ≤
      a * event w (fun x => d x = v)) (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ w x) :
    event w P ≤ a * ∑ x, w x := by
  have he : ∑ x, w x = ∑ v : Y, event w (fun x => d x = v) := by
    simpa [event] using divide w d (fun _ => True)
  rw [divide w d P,he,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases h : ∃ x, d x = v ∧ P x
  · exact hh v h
  push Not at h
  have ht (x : X) : ¬(d x = v ∧ P x) := fun hx => h x hx.1 hx.2
  have hn : 0 ≤ event w (fun x => d x = v) := sum_nonneg fun _ _ => by split <;> simp [hw]
  simpa only [event,ite_eq_right (ht _),sum_const_zero] using mul_nonneg ha hn

end XY.Square.Harbor
