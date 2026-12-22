module

public import XXZ.DikeShift

/-!
# Corner sets and the binary vertex data of a union of cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def Corner (p : Layout L N) (i j : p.Blocks) :=
  onEdge i.1 j.1 ∧ onEdge i.2.1 j.2.1 ∧ onEdge i.2.2 j.2.2

theorem near_of {i j k : Fin N} (hi : onEdge i k) (hj : onEdge j k) : near i j := by
  unfold onEdge at hi hj
  unfold Region.near
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> first | left; exact add_right_cancel (hi.trans hj.symm) | tauto | grind

theorem adjacent {i j k : p.Blocks} (hi : Corner p i k) (hj : Corner p j k) :
    Close p i j :=
  ⟨near_of hi.1 hj.1,near_of hi.2.1 hj.2.1,near_of hi.2.2 hj.2.2⟩

theorem corners (p : Layout L N) (z : Mark L N) {u v w : ℕ}
    (hu : u ≤ p.t.width) (hv : v ≤ p.x.width) (hw : w ≤ p.y.width) :
    Corner p (loc p z) (loc p (z + Sleet.offset L N u v w)) := by
  rw [offset_eq]
  exact ⟨corner p.t z.1 _ hu,coord_corner p.x z.2.1 _ hv,coord_corner p.y z.2.2 _ hw⟩

variable (p : Layout L N) (S : Finset p.Blocks)

def thick (i : p.Blocks) := ∃ j ∈ S, Close p i j

def label (i : p.Blocks) : Option Bool :=
  if i ∈ S then some false else if thick p S i then none else some true

def vertex (j : p.Blocks) : ℝ := if ∃ i ∈ S, Corner p i j then 0 else 1

end XY.Square.Dike
