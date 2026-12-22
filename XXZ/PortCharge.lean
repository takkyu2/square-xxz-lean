module

public import XXZ.PortMark

/-!
# Charge and owner mismatch on each layer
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
variable (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)

def test (F : Mark L N → ℝ) (u : Story L N) := Brook.full M.r.parity u M.mesh F
def edgeTest (g : M.q.Blocks → Bool) :=
  M.test (Cape.skin M.q (M.outer W) (M.coarse W f) g)
def left := M.edgeTest W f (fun _ => true)
def right := M.edgeTest W f (M.coarse W f)
def gap := M.test (Cape.gap M.p f M.s (M.outer W) (M.coarse W f))

end Board

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem charge (h : M.layer W H f u) :
    2*M.β*Ridge.extreme M.r.parity u ≤ M.load W f u + M.left W f u + M.right W f u +
      M.gap W f u :=
  (M.safe u).charge (M.bound u) h.1 M.even (by rw [M.scene.fine.x]; exact M.scene.even)
    M.scene.hb (M.realizes u) h.2.2 (M.round W f)

theorem actual_color (h : M.layer W H f u) (hi : M.inner W (loc M.p z))
    (hh : M.hue u (loopAt u z) ≠ f (loc M.p z)) :
    M.hue u (loopAt u z) = M.φ u (atMark u z) ∧ atMark u z ≠ M.owner u (loc M.p z) := by
  rw [h.2.2 _ hi] at hh
  obtain ⟨he,hne⟩ := (M.bound u).different (φ:=M.φ u) (M.safe u) hh
  exact ⟨congrArg _ he,hne⟩

end XY.Square.Port
