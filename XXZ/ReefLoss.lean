module

public import XXZ.ReefCube

/-!
# Charging a change in sampled label to an internal face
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

def loss (A : X → Prop) (f g : X → α) := ∑ x, diff (A x ∧ f x ≠ g x)

def localArea (i : q.Blocks) :=
  ∑ d, ∑ b, gradient p (A ∘ h.up) f d (h.down i b)

theorem item (i : q.Blocks) (j b : Bit) :
    diff (A i ∧ f (h.down i j) ≠ f (h.down i b)) ≤ localArea h A f i := by
  by_cases he : A i ∧ f (h.down i j) ≠ f (h.down i b)
  · rw [diff,ite_eq_left he]
    by_contra! ha
    have hf : Flat h f i := by
      intro z d hz
      have hx : gradient p (A ∘ h.up) f d (h.down i z) ≤ localArea h A f i :=
        le_trans (single_le_sum (f:=fun a => gradient p (A ∘ h.up) f d (h.down i a))
          (fun _ _ => Nat.zero_le _) (mem_univ z))
          (single_le_sum (f:=fun d => ∑ a, gradient p (A ∘ h.up) f d (h.down i a))
            (fun _ _ => Nat.zero_le _) (mem_univ d))
      by_contra hn
      have hu : Cross (A ∘ h.up) f (h.down i z) (h.down i z + arrow p d) :=
        ⟨by simpa [Split.up_down] using he.1,by simp [at_face,hz,he.1],hn⟩
      rw [gradient,edge,diff,ite_eq_left hu] at hx
      omega
    exact he.2 ((constant h f i hf j).symm.trans (constant h f i hf b))
  rw [diff,ite_eq_right he]
  exact Nat.zero_le _

theorem area_sum : ∑ i, localArea h A f i = area p (A ∘ h.up) f := by
  unfold area localArea
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm,← children h (gradient p (A ∘ h.up) f d)]

theorem change (b : Bit) :
    loss (A ∘ h.up) f (sample h f b ∘ h.up) ≤ 8 * area p (A ∘ h.up) f := by
  rw [loss,children h,← area_sum h A f]
  have hu (j : Bit) (i : q.Blocks) := item h A f i j b
  simp only [Function.comp_apply,h.up_down,sample]
  simpa only [sum_const,card_univ,bit_count,smul_eq_mul] using
    sum_le_sum (fun j (_ : j ∈ univ) => sum_le_sum fun i (_ : i ∈ univ) => hu j i)

end XY.Square.Reef
