module

public import XXZ.BrookSeam

/-!
# Moment budget for an active domain with a changing label
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (A : Mark L N → Prop) (f : Mark L N → α)

def bill (δ a d : ℝ) :=
  3 * volume L + 1 + (24*a^2 + 32*d) * (δ * tally A)
    + 16 * (δ * ((sv f true : ℝ) + sv f false)) + 2 * tv f

theorem cost_le (hd : 0 ≤ d) (ht : 0 ≤ δ) (a : ℝ) :
    Pier.cost (support A) (joins f) (seam f) δ a d ≤ bill A f δ a d := by
  have h₁ : (↑(Pier.total (support A)):ℝ) ≤ 4*tally A := by exact_mod_cast active_le A
  have h₂ : (↑(Pier.total (joins f)):ℝ) ≤ 2*((sv f true:ℝ)+sv f false) := by
    exact_mod_cast joins_total f
  have h₃ : (↑(Pier.total (seam f)):ℝ) ≤ tv f + volume L := by
    unfold volume; exact_mod_cast seam_total f
  unfold Pier.cost bill
  linear_combination (6*a^2 + 8*d)*δ*h₁ + 8*δ*h₂ + 2*h₃

def Yields (ho : 2 ∣ L+3) (a : ℝ) (Q : Fin N → Site L → ℝ) (H : Fin N → Edge L → ℝ)
    (δ : ℝ) (r : Story L N → ℝ) :=
  (∀ i, RangeOn (support A i) a (bonds (Q i))) ∧
  (∀ i, RangeOn (support A i) a (H i)) ∧
  ∀ u, Realized ho (table ho (support A) (joins f) (seam f) Q H) δ u (r u)

end XY.Square.Brook
