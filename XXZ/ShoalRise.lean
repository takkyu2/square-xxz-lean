module

public import XXZ.ShoalGuide

/-!
# Every loop meeting both sets admits a forward rise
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

theorem count : (marked u T).card ≤ (rises ho u T).card := by
  refine le_trans (card_le_card (t:=(rises ho u T).image (loopAt u)) ?_) card_image_le
  intro r hr
  obtain ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩ := (mem_filter.mp hr).2
  have hn : ¬Coil.read (guide ho u T) y = false := by rw [prescribed ho u T _ hb]; decide
  obtain ⟨z,hz,hs,ht⟩ := Coil.exit ho (P:=fun z => Coil.read (guide ho u T) z = false)
    (hx.trans hy.symm) (prescribed ho u T _ ha) hn
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hs,by simpa using ht⟩,hz.symm.trans hx⟩

theorem change (z : Mark L N)
    (h : Coil.read (guide ho u T) z ≠ Coil.read (guide ho u T) (Coil.forward ho u z)) :
    T (Coil.forward ho u z) = some (Coil.read (guide ho u T) (Coil.forward ho u z)) := by
  cases hg : T (Coil.forward ho u z) with
  | none => exact (h (steady ho u T z hg)).elim
  | some b => rw [prescribed ho u T _ hg]

end XY.Square.Shoal
