module

public import XXZ.WakeFinish

/-!
# A paired turn and a passing strand on the same time slice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {j k l : ℕ} {a b c w : Site L} {f : Edge L} {r : Fin N}

def beside (p : Layout L N) (x y : Site L) :=
  ∀ i, Region.Close p (zone p i x) (zone p i y)

theorem beside.refl (p : Layout L N) (x : Site L) : beside p x x :=
  fun _ => Dawn.self ..

theorem beside.symm (h : beside p x y) : beside p y x :=
  fun i => (h i).swap

theorem common (p : Layout L N) (hx : incident e x) (hy : incident e y) : beside p x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact beside.refl p _
  · exact fun i => Dawn.across p i e
  · exact fun i => (Dawn.across p i e).swap
  exact beside.refl p _

def near (x y : Site L) := x=y ∨ ∃ e, incident e x ∧ incident e y

def touches (x : Site L) (e : Edge L) := ∃ y, near x y ∧ incident e y

def place (u : Story L N) (z : Mark L N) :=
  ∃ i e w, (z.1 = i ∨ z.1 = i+1) ∧ u i = some (e,true) ∧
    touches z.2 e ∧ near z.2 w ∧ ¬incident e w ∧ loopAt u (i,w) = loopAt u z

theorem free (h : u i = some (e,true)) (ha : ¬incident e a) :
    loopAt u (i,a) = loopAt u (i+1,a) := by
  apply (nodes _).mpr
  intro v hv
  have he := hv i
  rw [Region.turns,Function.comp_apply,h] at he
  exact he.2.2 a ha

end XY.Square.Spar
