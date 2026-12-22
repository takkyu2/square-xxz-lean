module

public import XXZ.PinLinear
public import XXZ.CleanSource
public import XY.Fold

/-!
# Replacing a finite set of sites in a state without disturbing its complement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {u w : Table Y}

def fork (f : X ↪ Y) : Y ↪ Y × Bool where
  toFun y := (y,if y ∈ Set.range f then true else false)
  inj' _ _ he := congrArg Prod.fst he

theorem fork_apply (f : X ↪ Y) (y : Y) : fork f y = (y,if y ∈ Set.range f then true else false) := rfl

def splice (f : X ↪ Y) (u w : Table Y) := pull (fork f) (productState u w)

theorem splice_valid {f : X ↪ Y} (hu : Valid u) (hw : Valid w) : Valid (splice f u w) :=
  (hu.product hw).restrict (fork f)

theorem splice_mem {f : X ↪ Y} [Fintype Y] (hu : Valid u) (hw : Valid w) :
    splice f u w ∈ ensembles Y := (hu.product hw) Y (fork f)

theorem splice_left {f : X ↪ Y} (hu : Valid u) (hw : Valid w) {l : Word Y}
    (hl : ∀ y ∈ sites l, y ∉ Set.range f) : splice f u w l = u l := by
  have he : relabel (fork f) l = relabel (layer Y false) l := by
    refine List.map_congr_left (fun i hi => ?_)
    simp only [fork_apply,hl _ (mem_sites hi),ite_false,layer_apply]
  rw [splice,pull,he]
  exact congrFun (product_layer hu hw false) l

theorem splice_right {f : X ↪ Y} (hu : Valid u) (hw : Valid w) {l : Word Y}
    (hl : ∀ y ∈ sites l, y ∈ Set.range f) : splice f u w l = w l := by
  have he : relabel (fork f) l = relabel (layer Y true) l := by
    refine List.map_congr_left (fun i hi => ?_)
    simp only [fork_apply,hl _ (mem_sites hi),ite_true,layer_apply]
  rw [splice,pull,he]
  exact congrFun (product_layer hu hw true) l

theorem pure_valid [Fintype X] {v : Wave X} (hv : mass v = 1) : Valid (pureMoments v) :=
  fun _ _ g => pure_restrict g v hv

end XY.Square.Pin
