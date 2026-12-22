module

public import XXZ.SparWalk

/-!
# Four tests covering both possible directions of time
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

variable {H : ℕ}

def offset (H : ℕ) (d : Fin 4) : ℤ := (d.val:ℤ)*H-H

def window (p : Layout L N) (H : ℕ) (d : Fin 4) (j : p.Blocks) (a : Fin H) :=
  Tide.slide (slot p.t.size (j.1,0)) (offset H d + a.val)

def found (p : Layout L N) (H : ℕ) (j : p.Blocks) (u : Story L N) :=
  ∀ d : Fin 4, ∀ x ∈ Gale.ground p j,
    ∃ a, u (window p H d j a) = some ((x,false),true)

omit [NeZero N] in
theorem choose (h : p.t.width = 2*H) (j : Fin p.t.width) (b : ℤ)
    (hb : p.t.width ≤ |b|) :
    ∃ d : Fin 4, ∀ a : Fin H, between 0 b (offset H d + a.val - j.val) := by
  have hv : b ≤ -(p.t.width:ℤ) ∨ (p.t.width:ℤ) ≤ b := by rw [abs_eq_max_neg,le_max_iff] at hb; omega
  rcases hv with hv|hv <;> by_cases he : j.val < H
  · refine ⟨0,?_⟩
    intro a; norm_num [offset,between];omega
  · refine ⟨1,?_⟩
    intro a; norm_num [offset,between];omega
  · refine ⟨2,?_⟩
    intro a; norm_num [offset,between];omega
  refine ⟨3,?_⟩
  intro a; norm_num [offset,between];omega

end XY.Square.Spar
