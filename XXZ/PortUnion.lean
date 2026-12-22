module

public import XXZ.PortLayer

/-!
# Covering a footprint event by the fixed layers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

omit [Fintype I] in
theorem cover_sum (hw : ∀ x, 0 ≤ w x) (S : Finset I) (E : I → X → Prop)
    {P : X → Prop} (h : ∀ x, P x → ∃ i ∈ S, E i x) :
    event w P ≤ ∑ i ∈ S, event w (E i) := by
  unfold event
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun x _ => ?_
  have hh (i : I) (_ : i ∈ S) : 0 ≤ if E i x then w x else 0 := by split <;> simp [hw]
  by_cases hp : P x
  · obtain ⟨i,hi,he⟩ := h x hp
    rw [ite_eq_left hp]
    exact (ite_eq_left he).symm.trans_le (single_le_sum hh hi)
  rw [ite_eq_right hp]
  exact sum_nonneg hh

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem layers (w : Story L N → ℝ) (hw : ∀ u, 0 ≤ w u) (W : Finset M.r.Blocks) :
    event w (fun u => W = M.main u) ≤
      ∑ H ∈ (M.cells W).powerset, ∑ f ∈ Bay.fields M.p
        (Shore.inside (Shore.join M.s M.a) W) H, event w (M.layer W H f) := by
  let Y H := Bay.fields M.p (Shore.inside (Shore.join M.s M.a) W) H
  refine (cover_sum hw _ (fun H u => ∃ f ∈ Y H, M.layer W H f u) ?_).trans
    (sum_le_sum fun H _ => cover_sum hw (Y H) (M.layer W H) (fun _ h => h))
  intro u h
  obtain ⟨H,f,hc,hu⟩ := M.cover _ h
  exact ⟨H,hc.1,f,hc.2,hu⟩

end XY.Square.Port
