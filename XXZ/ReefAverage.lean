module

public import XXZ.ReefExpand

/-!
# Averaging a common representative over all eight child positions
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

variable (h : Split p q) (A : q.Blocks → Prop) (f : p.Blocks → α)

def sample (b : Bit) (i : q.Blocks) := f (h.down i b)

theorem direction (d : Dir) :
    ∑ b, ∑ i, gradient q A (sample h f b) d i ≤
      2 * ∑ j, gradient p (A ∘ h.up) f d j := by
  let F := gradient p (A ∘ h.up) f d
  have he : ∑ x, F (x+arrow p d) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addRight (arrow p d)) F
  change _ ≤ 2 * ∑ x, F x
  rw [two_mul]
  have ht : (∑ x, F x) + ∑ x, F x = ∑ x, (F x + F (x+arrow p d)) := by
    rw [sum_add_distrib,he]
  rw [ht,children h (fun x => F x + F (x+arrow p d))]
  refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
  have hx : gradient q A (sample h f b) d i =
      edge (A ∘ h.up) f (h.down i b) (h.down (i+arrow q d) b) := by
    simp only [gradient,sample,edge,Cross,Function.comp_apply,Split.up_down]
  rw [hx,stride]
  refine triangle _ _ _ (h.down i b + arrow p d) _ ?_
  simp only [Function.comp_apply,h.up_down,← stride]
  intro h₁ h₂
  rw [at_face]; split <;> assumption

end XY.Square.Reef
