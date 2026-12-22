module

public import XXZ.KiteDrift

/-!
# Passing a lower bound on a component fraction down to a child
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def share (p : Layout L N) (u : Story L N) (r : Component u) (i : p.Blocks) :=
  Facet.fraction (p.assignment u i) r

def flag (h : Split p q) (a : ℝ) := oddity q (octant h) a

theorem child (h : Split p q) (i : p.Blocks) (r : Component u)
    (he : ¬flag h a (h.up i) u) :
    share q u r (h.up i) ≤ share p u r i + a := by
  obtain ⟨b,hb⟩ := h.all_down i
  have hv : q.assignment u (h.up i) ∘ octant h b = p.assignment u i := by
    funext j
    simp only [Function.comp_apply,Layout.assignment,octant,h.pos,hb]
  have hh : |Facet.fraction (q.assignment u (h.up i) ∘ octant h b) r -
      Facet.fraction (q.assignment u (h.up i)) r| ≤ a :=
    le_of_not_gt fun h' => he ⟨b,r,h'⟩
  rw [hv] at hh
  unfold share
  linarith [(abs_le.mp hh).1]

end XY.Square.Kite
