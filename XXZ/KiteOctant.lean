module

public import XXZ.KiteReflect

/-!
# Invariance of comparisons with any child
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

variable {D : Type} [Fintype D] {F : I → Y → X} {m e : ℝ}

variable {h : Split p q}

def octant (h : Split p q) (b : Bit) (z : p.Inner) := h.embed (b,z)

omit [NeZero N] in
theorem symmetric (h : Split p q) (a : ℝ) : q.Symmetric (fails (octant h) a) := by
  have hx : Function.Involutive p.warpx := fun j => by simp [Layout.warpx]
  have hy : Function.Involutive p.warpy := fun j => by simp [Layout.warpy]
  have ht : Function.Involutive p.warpt := fun j => by simp [Layout.warpt]
  constructor
  · apply reflect q.warpx (fun j => by simp [Layout.warpx])
    intro b
    refine ⟨(b.1,b.2.1.rev,b.2.2),hx.toPerm,?_⟩
    funext z
    exact Prod.ext rfl (Prod.ext (Kite.rev h.x _ _) rfl)
  · apply reflect q.warpy (fun j => by simp [Layout.warpy])
    intro b
    refine ⟨(b.1,b.2.1,b.2.2.rev),hy.toPerm,?_⟩
    funext z
    exact Prod.ext rfl (Prod.ext rfl (Kite.rev h.y _ _))
  apply reflect q.warpt (fun j => by simp [Layout.warpt])
  intro b
  refine ⟨(b.1.rev,b.2),ht.toPerm,?_⟩
  funext z
  exact Prod.ext (Kite.rev h.t _ _) rfl

end XY.Square.Kite
