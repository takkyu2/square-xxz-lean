module

public import XXZ.PortSum

/-!
# The empty footprint and the minimum nonzero footprint size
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

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem empty (he : M.main u = ∅) : Ridge.extreme M.r.parity u = 0 := by
  have hh := (M.safe u).clipped (M.bound u) M.even (M.φ u)
  rw [← show M.main u = bulk M.r (buffered M.r (M.alert u)) from rfl,he,sum_empty] at hh
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [M.realizes u,(mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn)).resolve_left
    (by norm_num : (2:ℝ) ≠ 0),abs_zero]

theorem size (M : Board L N) (D : Finset M.r.Blocks) :
    bulk M.r D = ∅ ∨ volume L+1 ≤ (bulk M.r D).card := by
  by_cases he : bulk M.r D = ∅
  · exact .inl he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨A,ha,hx⟩ := foot_mem.mp hi
  have hs : A ⊆ bulk M.r D := fun x h => foot_mem.mpr ⟨A,ha,h⟩
  exact .inr (M.tall.trans (by exact_mod_cast (Tracks.in_chunks.mp ha).2.trans (card_le_card hs)))

end XY.Square.Port
