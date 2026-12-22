module

public import XXZ.SparPlace

/-!
# The two possible steps on a loop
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

def vertical (i r s : Fin N) := (r=i ∧ s=i+1) ∨ (r=i+1 ∧ s=i)

def path (u : Story L N) (z z' : Mark L N) :=
  (∃ i, vertical i z.1 z'.1 ∧ z'.2=z.2 ∧
    ∀ e, u i = some (e,true) → ¬incident e z.2) ∨
  ∃ i e, (z.1 = i ∨ z.1 = i+1) ∧ z'.1=z.1 ∧ u i=some (e,true) ∧
    incident e z.2 ∧ incident e z'.2

theorem enter_time (ho : 2 ∣ L+3) (i : Fin N) (x : Site L) :
    vertical i (enter ho i x).1 (leave ho i x).1 := by
  unfold vertical enter leave
  by_cases h : shade ho x = 0 <;> simp [h]

theorem cross_time (ho : 2 ∣ L+3) (i : Fin N) (e : Edge L) :
    (leave ho i (tip e)).1 = (enter ho i e.1).1 ∧
      (leave ho i e.1).1 = (enter ho i (tip e)).1 := by
  have hn : shade ho (tip e) = 0 ↔ shade ho e.1 ≠ 0 := by
    rw [shade_tip]; exact (show ∀ z : ZMod 2, z+1=0 ↔ z≠0 by decide) _
  by_cases h : shade ho e.1 = 0 <;> simp [enter,leave,hn,h]

end XY.Square.Spar
