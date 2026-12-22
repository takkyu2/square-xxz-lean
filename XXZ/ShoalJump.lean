module

public import XXZ.ShoalRise

/-!
# Reading the number of rises by discrete integration by parts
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

theorem jump (F : Mark L N → ℝ)
    (h : ∀ z b, T z = some b → F z = if b then a else 0) (z : Mark L N) :
    (value (guide ho u T) (Coil.forward ho u z) - value (guide ho u T) z) *
        F (Coil.forward ho u z) =
      if z ∈ rises ho u T then 2*a else 0 := by
  have hj (b c : Bool) (x : ℝ) (g : b ≠ c → x = if c then a else 0) :
      (Facet.val c - Facet.val b) * x = if b = false ∧ c = true then 2*a else 0 := by
    cases b <;> cases c <;> simp only [Facet.val] <;> norm_num at g ⊢ <;> simp [g]
  simp only [rises,mem_filter,mem_univ,true_and]
  exact hj _ _ _ (fun hc => h _ _ (change ho u T z hc))

end XY.Square.Shoal
