module

public import XXZ.ReefTriangle

/-!
# Single-scale rounding with uniform area and mismatch constants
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

structure Approx (s : Tower k p q) (A : q.Blocks → Prop)
    (f : p.Blocks → α) (g : q.Blocks → α) : Prop where
  select : ∀ y, ∃ x, s.up x = y ∧ g y = f x
  jump : 4^k * area q A g ≤ area p (A ∘ s.up) f
  near : loss (A ∘ s.up) f (g ∘ s.up) + 8 * area p (A ∘ s.up) f ≤
    8*2^k * area p (A ∘ s.up) f

theorem round (s : Tower k p q) (A : q.Blocks → Prop) (f : p.Blocks → α) :
    ∃ g, Approx s A f g := by
  induction s with
  | unit p =>
    exact ⟨f,fun y => ⟨y,rfl,rfl⟩,by simp [Tower.up],by simp [Tower.up,loss,diff]⟩
  | @next p q r k h s ih =>
    obtain ⟨b,hb⟩ := pick h (A ∘ s.up) f
    obtain ⟨g,hg⟩ := ih A (sample h f b)
    refine ⟨g,?_,?_,?_⟩
    · intro y
      obtain ⟨x,hx,hy⟩ := hg.select y
      exact ⟨h.down x b,by rw [Tower.up,Function.comp_apply,h.up_down,hx],hy⟩
    · rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 4 hg.jump).trans hb
    · have hl := triangle_loss ((A ∘ s.up) ∘ h.up) f (sample h f b ∘ h.up)
        ((g ∘ s.up) ∘ h.up)
      rw [inflated_loss] at hl
      rw [Tower.up,← Function.comp_assoc,← Function.comp_assoc]
      have hs := change h (A ∘ s.up) f b
      have hnear := hg.near
      exact mismatch (k:=k) hs hl hb hnear

end XY.Square.Reef
