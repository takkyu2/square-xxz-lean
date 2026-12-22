module

public import XXZ.BrookProbe

/-!
# The two boundary labels on the inactive cells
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

variable (ho : 2 ∣ L+3) (A : Mark L N → Prop) (T : Mark L N → Option Bool)
    (Q : Fin N → Site L → ℝ) (H : Fin N → Edge L → ℝ)

def devices := table ho (support A) (joins T) (seam T) Q H

theorem no_turn {f : Mark L N → α}
    (hn : (e,true) ∉ (table ho (support A) (joins f) (seam f) Q H i).cut) :
    f (i,e.1) = f (i,tip e) ∧ f (i+1,e.1) = f (i+1,tip e) :=
  off_join f (fun he => hn ((onface _ _ _).mpr he))

theorem untouched {f : Mark L N → α}
    (hn : (e,false) ∉ (table ho (support A) (joins f) (seam f) Q H i).cut) :
    ¬A (i,e.1) ∧ ¬A (i,tip e) := by
  have he : e ∉ support A i := fun h => hn ((Pier.off _ _ _).mpr h)
  exact ⟨fun h => he (active A h (.inl rfl)),fun h => he (active A h (.inr rfl))⟩

theorem barrier
    (hc : ∀ i (e : Edge L), ¬A (i,e.1) → ¬A (i,tip e) →
      ∃ b, T (i,e.1) = some b ∧ T (i,tip e) = some b) :
    WallsOk (devices ho A T Q H) T := by
  refine ⟨fun i x hx => (off_seam T hx).1,fun i e => no_turn ho A Q H,?_⟩
  intro i e he
  exact hc i e (untouched ho A Q H he).1 (untouched ho A Q H he).2

end XY.Square.Brook
