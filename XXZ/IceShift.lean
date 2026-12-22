module

public import XXZ.FlakeStable

/-!
# Staggered records and the spatial shift action
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

def pull (a : Site L) : Equiv.Perm (Config (Site L)) where
  toFun σ x := σ (x+a)
  invFun σ x := σ (x-a)
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

def slideEdge (a : Site L) (e : Edge L) : Edge L := (e.1-a,e.2)
def slideLetter (a : Site L) : Letter L → Letter L :=
  Option.map (fun m => (slideEdge a m.1,m.2))

theorem tip_slide (a : Site L) (e : Edge L) :
    tip (slideEdge a e) = tip e-a := by
  unfold tip slideEdge
  simp only
  abel

theorem quiet_slide (a : Site L) (e : Edge L) (σ τ : Config (Site L)) :
    Quiet (slideEdge a e) (pull a σ) (pull a τ) ↔ Quiet e σ τ := by
  constructor
  · intro h x hx
    have := h (x-a) (by
      rw [incident,tip_slide]
      simpa only [incident,slideEdge,sub_left_inj] using hx)
    simpa [pull] using this
  intro h x hx
  apply h (x+a)
  rw [incident,tip_slide] at hx
  simpa only [incident,slideEdge,eq_sub_iff_add_eq] using hx

theorem paired_slide (a : Site L) (l : Letter L) (σ τ : Config (Site L)) :
    Paired (slideLetter a l) (pull a σ) (pull a τ) ↔ Paired l σ τ := by
  cases l with
  | none => exact (pull a).injective.eq_iff
  | some m =>
    change Paired (some (slideEdge a m.1,m.2)) _ _ ↔ _
    simp only [Paired,quiet_slide,(pull a).injective.eq_iff,tip_slide]
    simp [pull,slideEdge]

end XY.Square.Ice
