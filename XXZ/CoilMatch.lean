module

public import XXZ.CoilRoute

/-!
# Paired colors are invariant under the directed transitions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Coil

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Ridge

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)

def read (v : Film L N) (z : Mark L N) := v z.1 z.2

theorem straight (v : Film L N) (i : Fin N) (x : Site L) :
    read v (enter ho i x) = read v (leave ho i x) ↔ v i x = v (i+1) x := by
  unfold read enter leave
  split <;> simp [eq_comm]

theorem bent (v : Film L N) (i : Fin N) (e : Edge L) :
    (read v (enter ho i e.1) = read v (leave ho i (tip e)) ∧
     read v (enter ho i (tip e)) = read v (leave ho i e.1)) ↔
    v i e.1 = v i (tip e) ∧ v (i+1) e.1 = v (i+1) (tip e) := by
  have hh := shade_tip ho e
  have hn : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [hh]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  by_cases h : shade ho e.1 = 0 <;> simp [read,enter,leave,hn,h,eq_comm,and_comm]

theorem matched (v : Film L N) (i : Fin N) (l : Letter L) :
    Paired (Region.plain l) (v i) (v (i+1)) ↔
      ∀ x, read v (enter ho i x) = read v (leave ho i (across l x)) := by
  cases l with
  | none => simp [Region.plain,across,Paired,straight,funext_iff]
  | some m =>
    rcases m with ⟨e,_|_⟩
    · simp [Region.plain,across,Paired,straight,funext_iff]
    change Paired (some (e,true)) _ _ ↔ ∀ x, _ = read v
      (leave ho i (Equiv.swap e.1 (tip e) x))
    simp only [Paired,ite_true]
    constructor
    · rintro ⟨h₁,h₂,hq⟩ x
      have he := (bent ho v i e).mpr ⟨h₁,h₂⟩
      by_cases hx : incident e x
      · rcases hx with rfl|rfl
        · rw [Equiv.swap_apply_left]; exact he.1
        rw [Equiv.swap_apply_right]; exact he.2
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) (fun h => hx (.inr h)),straight]
      exact hq x hx
    intro h
    have he := h e.1
    have hf := h (tip e)
    rw [Equiv.swap_apply_left] at he
    rw [Equiv.swap_apply_right] at hf
    obtain ⟨hs,ht⟩ := (bent ho v i e).mp ⟨he,hf⟩
    refine ⟨hs,ht,fun x hx => ?_⟩
    have hu := h x
    rwa [Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) (fun h => hx (.inr h)),straight] at hu

end XY.Square.Coil
