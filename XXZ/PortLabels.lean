module

public import XXZ.PortBoard

/-!
# Canonical labels and colorings of each individual configuration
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
variable (M : Board L N) (u : Story L N)

def alert := Shore.alerts M.s M.a M.n M.B M.m M.e u (M.G u)
def enlarged := buffered M.r (M.alert u)
def main := bulk M.r (M.enlarged u)
def owner := Ice.chosen M.n M.B M.e M.p u
def trouble (i : M.p.Blocks) := Ice.trouble M.n M.B M.m M.e M.p i u

theorem safe : Shore.Ground M.s M.a (M.alert u) u (M.G u) (M.owner u) :=
  Shore.ground M.s M.a M.scene.fine M.hm u (M.G u)

def φ := (Ridge.realizes M.r.parity u).choose
def θ := ((M.safe u).bind M.high M.r.parity).choose
def hue := M.φ u ∘ M.θ u

theorem realizes :
    Ridge.extreme M.r.parity u = |particle (dye M.r.parity (color u (M.φ u) 0))| :=
  (Ridge.realizes M.r.parity u).choose_spec

theorem bound : Binding M.r.parity M.r (M.alert u) u (M.G u) (M.θ u) :=
  ((M.safe u).bind M.high M.r.parity).choose_spec

end Board

end XY.Square.Port
