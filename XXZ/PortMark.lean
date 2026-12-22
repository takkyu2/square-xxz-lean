module

public import XXZ.PortLabels

/-!
# Admissible fields and their charge at fixed footprint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

namespace Board
variable (M : Board L N) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
  (f : M.p.Blocks → Bool)

def outer := Shore.inside M.a W
def inner := M.outer W ∘ M.s.up
def cells := Bay.domain (Shore.join M.s M.a) W
def flags := Bay.listBad M.s M.a W M.n M.B M.m M.e
def legal := Bay.support M.s M.a W H f
def coarse := Bay.rounded M.s M.a W f
def selected := Cape.target M.q (M.outer W) (M.coarse W f)
def inventory := Bank.offers M.q (M.outer W) (M.coarse W f)
def load (u : Story L N) := Cape.load M.r.parity M.mesh M.p (M.inner W) f u (M.hue u)
  (M.selected W f u)

def layer (u : Story L N) :=
  W = M.main u ∧ H = M.flags W u ∧ Coincide M.s M.a W f (M.owner u) (M.φ u)

theorem round : Approx M.s (M.outer W) f (M.coarse W f) := Bay.rounded_spec ..

theorem cover {u : Story L N} (hw : W = M.main u) :
    ∃ H f, M.legal W H f ∧ M.layer W H f u := by
  obtain ⟨g,hg,h⟩ := Bay.assign M.scene.fine M.s M.a W u (M.φ u) M.m M.e
  exact ⟨M.flags W u,g,hg,hw,rfl,h⟩

end Board

end XY.Square.Port
