module

public import XXZ.PierStable

/-!
# A compact space containing all admissible bond fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def ceiling (S : Finset (Edge L)) (a : ℝ) (e : Edge L) := if e ∈ S then a else 0
abbrev Box (S : Finset (Edge L)) (a : ℝ) :=
  ∀ e, ↥(Set.Icc (-(ceiling S a e)) (ceiling S a e))

variable {S : Finset (Edge L)} {b : Edge L → ℝ}

def pack (h : RangeOn S a b) : Box S a :=
  fun e => ⟨b e,abs_le.mp (h e)⟩

def param (r : Box S a) : Edge L → ℝ := fun e => (r e).val

theorem within (r : Box S a) : RangeOn S a (param r) :=
  fun e => abs_le.mpr (r e).property

theorem cont (e : Edge L) : Continuous fun r : Box S a => param r e :=
  continuous_subtype_val.comp (continuous_apply e)

abbrev Pair (S : Finset (Edge L)) (a : ℝ) := Box S a × Box S a

def matrix (ho : 2 ∣ L+3) (T : Finset (Record L)) (U : Finset (Site L)) (r : Pair S a) :=
  (probe ho (param r.1) (param r.2) T U).toFrame

end XY.Square.Pier
