module

public import XXZ.BayEntropy

/-!
# Fixed labels for the three boundary tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {P : p.Blocks → Component u} {θ : Brook.Loop u → Component u}
  {φ : Component u → Bool}

def support (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks) (H : Finset p.Blocks)
    (f : p.Blocks → Bool) :=
  H ∈ (domain (Shore.join s a) W).powerset ∧
    f ∈ fields p (Shore.inside (Shore.join s a) W) H

def rounded (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks) (f : p.Blocks → Bool) :=
  (Reef.round s (Shore.inside a W) f).choose

theorem rounded_spec (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks)
    (f : p.Blocks → Bool) :
    Approx s (Shore.inside a W) f (rounded s a W f) :=
  (Reef.round s (Shore.inside a W) f).choose_spec

theorem inner_eq (s : Tower k p q) (a : Tower j q r) (W : Finset r.Blocks) :
    Shore.inside a W ∘ s.up = Shore.inside (Shore.join s a) W := by
  funext x
  rw [Function.comp_apply,Shore.inside,Shore.inside,join_up]

theorem area_le {H : Finset p.Blocks} (h : support s a W H f) :
    (Reef.area p (Shore.inside a W ∘ s.up) f:ℝ) ≤ 3*H.card := by
  rw [inner_eq]
  exact_mod_cast variation h.2

end XY.Square.Bay
