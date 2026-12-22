module

public import XXZ.DockImage

/-!
# Exterior layers preserve arbitrary fixed joint decay at a fixed cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : X → Finset r.Blocks}

def padRate (a : ℝ) := 27*(a+Real.log 2)
def pairRate (a : ℝ) := 2*(a+2*Real.log 2)

theorem pad_nonneg (ha : 0 ≤ a) : 0 ≤ padRate a := by
  unfold padRate; positivity

theorem pair_nonneg (ha : 0 ≤ a) : 0 ≤ pairRate a := by
  unfold pairRate; positivity

theorem pad (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (ha : 0 ≤ a)
    (hd : Rare w Z (padRate a) (fun i x => i ∈ D x)) :
    Rare w Z a (fun i x => i ∈ Dike.around r (D x)) := by
  let E := fun b : Dawn.Box => fun i x => i + Dawn.delta r b ∈ D x
  have he (b) : Rare w Z (padRate a) (E b) :=
    Region.rename hw hd (Equiv.addRight (Dawn.delta r b)).injective
  have hb : (Fintype.card Dawn.Box:ℝ) = 27 := by norm_num [Dawn.Box,Dir]
  have hv : padRate a/Fintype.card Dawn.Box - Real.log 2 = a := by
    rw [hb,padRate];ring
  refine (Ice.cover hw hz (pad_nonneg ha) he (H:=fun i x => i ∈ Dike.around r (D x)) ?_).restrict
    hw hz hv.ge (fun _ _ h => h)
  intro i x hi
  obtain ⟨j,hj,hc⟩ := (Dike.around_mem ..).mp hi
  obtain ⟨b,hb⟩ := Dawn.move_box hc
  exact ⟨b,by unfold E; rwa [hb]⟩

end XY.Square.Dock
