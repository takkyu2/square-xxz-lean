module

public import XXZ.ReefTower

/-!
# Volume and internal surface along a tower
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
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

namespace Tower

theorem volume (s : Tower k p q) (f : q.Blocks → ℕ) :
    ∑ x, f (s.up x) = 8^k * ∑ y, f y := by
  induction s with
  | unit => simp [up]
  | next h s ih =>
    rw [up]
    change ∑ x, (f ∘ s.up) (h.up x) = _
    rw [inflated h]
    simpa only [Function.comp_apply,pow_succ',mul_assoc] using congrArg (8 * ·) (ih f)

theorem surface (s : Tower k p q) (A : q.Blocks → Prop) (g : q.Blocks → α) :
    area p (A ∘ s.up) (g ∘ s.up) = 4^k * area q A g := by
  induction s with
  | unit => simp [up]
  | next h s ih =>
    rw [up,← Function.comp_assoc,← Function.comp_assoc,grow,ih,pow_succ',mul_assoc]

theorem onto (s : Tower k p q) : Function.Surjective s.up := by
  intro x
  exact ⟨loc p (q.pos x 0),(s.at_mark _).trans (Brook.locate q x 0)⟩

theorem units (s : Tower k p q) (A : q.Blocks → Prop) :
    Brook.tally (A ∘ s.up) = 8^k * Brook.tally A := by
  simp only [Brook.tally_eq]
  exact s.volume (fun y => diff (A y))

end Tower

end XY.Square.Reef
