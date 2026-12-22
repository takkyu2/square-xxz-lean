module

public import XXZ.ReefDefect

/-!
# The error field pays only the internal area at the fine scale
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

variable {s : Tower k p q} {A : q.Blocks → Prop} {f : p.Blocks → α} {g : q.Blocks → α}

theorem part (p : Layout L N) (A : p.Blocks → Prop) (f : p.Blocks → α) (d : Dir) :
    ∑ i, gradient p A f d i ≤ area p A f :=
  single_le_sum (f:=fun y => ∑ i, gradient p A f y i) (fun _ _ => Nat.zero_le _) (mem_univ d)

theorem Approx.area_le (h : Approx s A f g) :
    area p (A ∘ s.up) (g ∘ s.up) ≤ area p (A ∘ s.up) f :=
  (s.surface A g).trans_le h.jump

theorem Approx.jump_le (h : Approx s A f g) (hr : Regular p (A ∘ s.up) f (g ∘ s.up))
    (m : α → ℝ) (d : Dir) :
    Brook.tally (Brook.jump p (defect (A ∘ s.up) f (g ∘ s.up) m) d) ≤ 2*area p (A ∘ s.up) f := by
  rw [Brook.tally_eq,two_mul]
  refine (sum_le_sum (fun i _ => at_edge _ _ _ hr m d i)).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add (part p _ _ _) ((part p _ _ _).trans h.area_le)

theorem Approx.volume_le (h : Approx s A f g) :
    Brook.tally (fun i => (A ∘ s.up) i ∧ f i ≠ (g ∘ s.up) i) ≤
      8*2^k * area p (A ∘ s.up) f := by
  rw [Brook.tally_eq]
  exact (Nat.le_add_right _ _).trans h.near

end XY.Square.Reef
