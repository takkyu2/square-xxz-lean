module

public import XXZ.ShoalMemory

/-!
# Coloring successive traversals between two prescribed sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (u : Story L N) (T : Mark L N → Option Bool)

def guide : Film L N := fun i x => decide (high (Coil.forward ho u) T (i,x))

theorem prescribed (z : Mark L N) {b : Bool} (he : T z = some b) :
    Coil.read (guide ho u T) z = b := by
  cases b <;> simp [Coil.read,guide,memory _ _ _ _ he]

theorem steady (z : Mark L N) (he : T (Coil.forward ho u z) = none) :
    Coil.read (guide ho u T) z = Coil.read (guide ho u T) (Coil.forward ho u z) := by
  change decide (high _ _ z) = decide (high _ _ (Coil.forward ho u z))
  simp [persist (Coil.forward ho u) T z he]

theorem agree (z : Mark L N) (he : T z = T (Coil.forward ho u z)) :
    Coil.read (guide ho u T) z = Coil.read (guide ho u T) (Coil.forward ho u z) := by
  cases h : T (Coil.forward ho u z) with
  | none => exact steady ho u T z h
  | some b => exact (prescribed ho u T z (he.trans h)).trans (prescribed ho u T _ h).symm

def traverses (u : Story L N) (T : Mark L N → Option Bool) (r : Component (Region.turns u)) :=
  (∃ z, loopAt u z = r ∧ T z = some false) ∧ (∃ z, loopAt u z = r ∧ T z = some true)

def marked := univ.filter (traverses u T)

def rises := univ.filter fun z => Coil.read (guide ho u T) z = false ∧
    Coil.read (guide ho u T) (Coil.forward ho u z) = true

end XY.Square.Shoal
