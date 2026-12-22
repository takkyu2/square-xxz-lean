module

public import XXZ.ReefArea

/-!
# Expanding a coarse profile multiplies its internal area by exactly four
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

variable (h : Split p q) (A : q.Blocks → Prop)

theorem four (d : Dir) : (univ.filter (fun b : Bit => bit b d = 1)).card = 4 := by
  rcases d with _|(_|_) <;> decide

theorem grow (f : q.Blocks → α) :
    area p (A ∘ h.up) (f ∘ h.up) = 4*area q A f := by
  rw [area,area,Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [children h]
  have he (b : Bit) :
      (∑ y, gradient p (A ∘ h.up) (f ∘ h.up) d (h.down y b)) =
      if bit b d = 1 then ∑ y, gradient q A f d y else 0 := by
    by_cases hb : bit b d = 1
    · rw [ite_eq_left hb]
      refine sum_congr rfl fun y _ => ?_
      change edge A f (h.up (h.down y b)) (h.up (h.down y b + arrow p d)) = _
      rw [h.up_down,at_face,ite_eq_left hb]
      rfl
    rw [ite_eq_right hb]
    refine sum_eq_zero fun y _ => ?_
    change edge A f (h.up (h.down y b)) (h.up (h.down y b + arrow p d)) = _
    rw [h.up_down,at_face,ite_eq_right hb,Reef.self]
  simp only [he,← sum_filter,sum_const,four,smul_eq_mul]

end XY.Square.Reef
