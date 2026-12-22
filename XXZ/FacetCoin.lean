module

public import XXZ.FacetRemove

/-!
# Uniform averages on finite spaces and exceptional sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
variable {a m ε : ℝ}

theorem uniform_const [Nonempty D] (a : ℝ) : uniform (fun _ : D => a) = a := by
  have hc : 0 < (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [uniform,mul_div_cancel_left₀ a hc.ne']

theorem uniform_le {f g : D → ℝ} (h : ∀ d, f d ≤ g d) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun d _ => h d) (by positivity)

theorem uniform_add (f g : D → ℝ) :
    uniform (fun d => f d + g d) = uniform f + uniform g := by
  rw [uniform,uniform,uniform,sum_add_distrib,add_div]

theorem uniform_scale (r : ℝ) (f : D → ℝ) :
    uniform (fun d => r * f d) = r * uniform f := by
  rw [uniform,uniform,← Finset.mul_sum,mul_div_assoc]

theorem uniform_sub (f g : D → ℝ) :
    uniform (fun d => f d - g d) = uniform f - uniform g := by
  rw [uniform,uniform,uniform,sum_sub_distrib,sub_div]

theorem uniform_outer (f : X → D → ℝ) :
    uniform (fun d => uniform (fun x => f x d)) =
      uniform (fun x => uniform (fun d => f x d)) := by
  simp only [uniform,← Finset.sum_div]
  rw [sum_comm,div_right_comm]

theorem uniform_comp (f : D → ℝ) (e : Equiv.Perm D) : uniform (f ∘ e) = uniform f := by
  rw [uniform,uniform,show (∑ d, (f ∘ e) d) = _ from Equiv.sum_comp e f]

theorem share_nn (p : D → Prop) : 0 ≤ share p :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (by positivity)

theorem share_eq (p : D → Prop) : share p = uniform (fun d => if p d then 1 else 0) := rfl

theorem share_or (p q : D → Prop) :
    share (fun d => p d ∨ q d) ≤ share p + share q := by
  rw [share_eq,share_eq,share_eq,← uniform_add]
  apply uniform_le
  intro d
  by_cases hp : p d <;> by_cases hq : q d <;> simp [hp,hq]

theorem share_comp (p : D → Prop) (e : Equiv.Perm D) : share (p ∘ e) = share p :=
  uniform_comp (fun d => if p d then 1 else 0) e

theorem rare_complement [Nonempty D] {p : D → Prop} (h : share p < 1) : ∃ d, ¬p d := by
  by_contra! hc
  rw [share_eq] at h
  simp only [hc,ite_true,uniform_const,lt_self_iff_false] at h

end XY.Square.Facet
