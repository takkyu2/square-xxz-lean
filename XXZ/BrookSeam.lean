module

public import XXZ.BrookSurface

/-!
# A single time seam independent of the number of transitions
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

variable (f : Mark L N → α)

theorem seam_total : Pier.total (seam f) ≤ tv f + Fintype.card (Site L) := by
  let j : Fin N := ⟨N-1,Nat.sub_lt (NeZero.pos _) one_pos⟩
  have h : tv f + Fintype.card (Site L) =
      ∑ i, (tally (fun x => f (i,x) ≠ f (i+1,x)) +
        if i = j then Fintype.card (Site L) else 0) := by
    rw [tv,by_time,sum_add_distrib]
    simp only [time,sum_ite_eq',mem_univ,ite_true]
  rw [h]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = j
  · rw [ite_eq_left hi]
    exact (card_le_univ _).trans (Nat.le_add_left _ _)
  have he : i.val+1 ≠ N := fun he => hi (Fin.ext (show i.val = N-1 by omega))
  simp [seam,he,tally,hi]

theorem off_seam (h : x ∉ seam f i) :
    f (i,x) = f (i+1,x) ∧ i.val+1 < N := by
  simp [seam] at h
  exact ⟨h.1,by have := h.2; omega⟩

theorem off_join (h : e ∉ joins f i) :
    f (i,e.1) = f (i,tip e) ∧ f (i+1,e.1) = f (i+1,tip e) := by
  simpa [joins,breaks] using h

end XY.Square.Brook
