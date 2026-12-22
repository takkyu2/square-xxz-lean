module

public import XXZ.CapeStep

/-!
# A spatial turn also preserves face adjacency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem link_bend (p : Layout L N) (ho : 2 ∣ L+3) (i : Fin N) (e : Edge L) :
    Link p (loc p (enter ho i e.1)) (loc p (leave ho i (tip e))) ∧
      Link p (loc p (enter ho i (tip e))) (loc p (leave ho i e.1)) := by
  have hn : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [shade_tip]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  by_cases h : shade ho e.1 = 0 <;> simp only [loc,enter,leave,hn,h,ne_eq,not_true_eq_false,
    not_false_eq_true,ite_true,ite_false] <;> exact ⟨link_edge ..,(link_edge ..).flip⟩

theorem link (p : Layout L N) (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :
    Link p (loc p z) (loc p (Coil.forward ho u z)) := by
  obtain ⟨⟨i,x⟩,rfl⟩ := (input L N ho).surjective z
  change Link p (loc p (enter ho i x)) (loc p (Coil.forward ho u (enter ho i x)))
  rw [forward_at]
  cases u i with
  | none => exact link_plain ..
  | some m =>
    rcases m with ⟨e,_|_⟩
    · exact link_plain ..
    simp only [Coil.across]
    by_cases hx : incident e x
    · rcases hx with rfl|rfl
      · rw [Equiv.swap_apply_left]; exact (link_bend p ho i e).1
      rw [Equiv.swap_apply_right]; exact (link_bend p ho i e).2
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) (fun h => hx (.inr h))]
    exact link_plain ..

end XY.Square.Cape
