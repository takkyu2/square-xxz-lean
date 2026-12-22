module

public import XXZ.SparThrough

/-!
# Until the first insertion opportunity the path remains on two adjacent sites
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

def stuck (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) (l : ℕ) :=
  ∀ i < l, ¬place u (visit ho u z i)

theorem stuck.holds (hs : stuck ho u z l) (hj : j ≤ l) :
    Spar.holds u z.2 (visit ho u z j) := by
  induction j with
  | zero => exact ⟨.inl rfl,rfl⟩
  | succ j ih =>
    rw [visit_succ]
    exact preserved (hs _ hj) (move ..) (Coil.loop_step ..) (ih (by omega))

end XY.Square.Spar
