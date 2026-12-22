module

public import XXZ.KiteChange

/-!
# Conditional probability at least one half for the scalar test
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

omit [Fintype I] in
theorem probable {h : X → D} (he : moved F a h) :
    1/2 ≤ share (fun f : D → Bool => fails F a (f ∘ h)) := by
  obtain ⟨i,r,hr⟩ := he
  let P := fun f : D → Bool => fails F a (f ∘ h)
  have hb := share_or P (P ∘ Facet.toggle r)
  rw [share_comp,share_eq] at hb
  have hh (f) : P f ∨ (P ∘ Facet.toggle r) f := split h i r hr f
  simp only [ite_eq_left (hh _),uniform_const] at hb
  change 1/2 ≤ share P
  linarith

end XY.Square.Kite
