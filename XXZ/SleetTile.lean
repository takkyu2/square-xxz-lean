module

public import XXZ.SleetPanel

/-!
# Translations of a tiling by equal square prisms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {D : ℕ}

def Tiling (D R : ℕ) (o : I → Mark L N) :=
  Function.Bijective (fun p : I × Facet.Grid D R R => o p.1 + span L N p.2)

theorem tiled (p : Layout L N) (ht : p.t.width = D) (hx : p.x.width = R)
    (hy : p.y.width = R) : Tiling D R (pin p) := by
  have he : Function.Bijective (fun z : p.Blocks × p.Inner => pin p z.1 + span L N z.2) := by
    simp_rw [pin_add]
    exact (panel p.t.size p.x.size p.y.size).bijective
  unfold Layout.Inner at he
  rw [ht,hx,hy] at he
  exact he

variable {o : I → Mark L N}

def Tiling.perm (h : Tiling D R o) (z : Mark L N) : I × Facet.Grid D R R ≃ Mark L N :=
  (Equiv.ofBijective _ h).trans (Equiv.addRight z)

omit [Fintype I] in
theorem Tiling.eval (h : Tiling D R o) (z : Mark L N) (i : I) (j : Facet.Grid D R R) :
    h.perm z (i,j) = o i + z + span L N j := add_right_comm _ _ _

end XY.Square.Sleet
