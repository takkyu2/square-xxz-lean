module

public import XXZ.PierContinuity

/-!
# Simultaneous bounds over every support and every cut pattern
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

variable (ho : 2 ∣ L+3)

theorem simultaneous (ht : 0 < t) (hk : 2*t < K) (h₁ : 1 ≤ K) (h₂ : K ≤ 2)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (hb : 0 < β) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ (T : Finset (Record L)) (U : Finset (Site L)) (S : Finset (Edge L))
      (b h : Edge L → ℝ), RangeOn S a b → RangeOn S a h →
      ‖operator (probe ho b h T U).toFrame t K (dt N*β)‖ ≤
        Real.exp (dt N * β * (Frost.top t K L + fee t K a S T + c)) := by
  apply eventually_all.mpr
  intro T
  apply eventually_all.mpr
  intro U
  apply eventually_all.mpr
  intro S
  filter_upwards [family (matrix ho T U) (diagonal_cont ho T U S a)
    (other_cont ho T U S t K a)
    (fun r => valid ho T U (within r.1) (within r.2) ht hk h₁ h₂ ha ha') hb hc] with N hn
  intro b h hB hH
  exact hn (pack hB,pack hH)

end XY.Square.Pier
