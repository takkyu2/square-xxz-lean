module

public import XXZ.ReefFace

/-!
# Total variation counted only on internal faces of a prescribed footprint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

def diff (P : Prop) := if P then 1 else (0 : ℕ)

def Cross (A : X → Prop) (f : X → α) (x y : X) :=
  A x ∧ A y ∧ f x ≠ f y

def edge (A : X → Prop) (f : X → α) (x y : X) :=
  diff (Cross A f x y)

def gradient (p : Layout L N) (A : p.Blocks → Prop) (f : p.Blocks → α)
    (d : Dir) (i : p.Blocks) := edge A f i (i+arrow p d)

def area (p : Layout L N) (A : p.Blocks → Prop) (f : p.Blocks → α) :=
  ∑ d, ∑ i, gradient p A f d i

omit [Fintype X] in
theorem self (A : X → Prop) (f : X → α) (i : X) : edge A f i i = 0 := by
  simp [edge,diff,Cross]

omit [Fintype X] in
theorem triangle (A : X → Prop) (f : X → α) (i j k : X)
    (h : A i → A k → A j) : edge A f i k ≤ edge A f i j + edge A f j k := by
  by_cases he : Cross A f i k
  · obtain ⟨hi,hk,hf⟩ := he
    have hj := h hi hk
    by_cases hg : f i = f j
    · simp [edge,diff,Cross,hi,hj,hk,← hg,hf]
    simp only [edge,diff,Cross,hi,hj,hk,true_and]
    split <;> omega
  simp [edge,diff,he]

end XY.Square.Reef
