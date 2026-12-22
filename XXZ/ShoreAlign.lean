module

public import XXZ.ShoreAverage

/-!
# Alignment between two dyadic scales in the absence of local defects
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable [NeZero n] [NeZero B] {m e : ℝ}

theorem agree_large (s : Tower k p q) (hp : Sleet.Fits p n B) (hm : 2*e < m)
    (x : q.Blocks) (l : Component u)
    (hl : ∀ a ≠ l, Facet.fraction (q.assignment u x) a ≤ e)
    (h : ∀ i, s.up i = x → ¬Ice.trouble n B m e p i u) (i : p.Blocks) (hi : s.up i = x) :
    Ice.chosen n B e p u i = l := by
  by_contra hne
  have hg := constant s (Ice.chosen n B e p u) x (fun y hy => Ice.agree hp u y (h y hy))
  have hx : m-e ≤ Facet.fraction (q.assignment u x) (Ice.chosen n B e p u i) := by
    refine transfer s u _ _ (fun y hy => ?_)
    rw [hg i y hi hy]
    linarith [(abs_le.mp (Ice.share_control hp u y (h y hy)).1).1]
  linarith [hl _ hne]

end XY.Square.Shore
