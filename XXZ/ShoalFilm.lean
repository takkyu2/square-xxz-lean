module

public import XXZ.CanalBalance

/-!
# Completing the post-transition colors after a cut
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (d : Gate L) (l : Letter L)

def Turn (l : Letter L) (x : Site L) := ∃ e, l = some (e,true) ∧ incident e x

def Loose (σ τ : Config (Site L)) :=
  (∀ x, ¬Turn l x → x ∉ d.slots → σ x = τ x) ∧
    (∀ m, l = some m → m ∉ d.cut → σ m.1.1 = σ (tip m.1) ∧
      (m.2 = true → τ m.1.1 = τ (tip m.1)))

def after (σ τ : Config (Site L)) : Config (Site L) :=
  fun x => if Turn l x then τ x else σ x

theorem after_straight (h : ∀ x, ¬ Turn l x) (σ τ : Config (Site L)) :
    after l σ τ = σ := by funext x; simp [after,h]

theorem after_turn (hi : incident e x) :
    after (some (e,true)) σ τ x = τ x :=
  ite_eq_left ⟨e,rfl,hi⟩

theorem after_ok (h : Loose d l σ τ) : fits d l σ (after l σ τ) τ := by
  refine ⟨fun x hx => ?_,?_⟩
  · unfold after
    split
    · rfl
    exact h.1 x ‹_› hx
  cases l with
  | none => exact (after_straight _ (by simp [Turn]) σ τ).symm
  | some m =>
    simp only
    rcases m with ⟨e,_|_⟩
    · rw [after_straight _ (by simp [Turn]) σ τ]
      split
      · exact fun x _ => rfl
      have he := (h.2 (e,false) rfl ‹_›).1
      exact ⟨he,he,rfl⟩
    have hq : Quiet e σ (after (some (e,true)) σ τ) := by
      intro x hx
      simp [after,Turn,hx]
    split
    · exact hq
    obtain ⟨ha,hb⟩ := h.2 (e,true) rfl ‹_›
    exact ⟨ha,(after_turn (.inl rfl)).trans ((hb rfl).trans
      (after_turn (.inr rfl)).symm),hq⟩

end XY.Square.Shoal
