module

public import XXZ.WakeBound

/-!
# No gaps between consecutive matching scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

theorem select (hl : 32 ≤ l) (hk : 4*depth l l < k) :
    ∃ i, 2*depth l i ≤ k ∧ k ≤ 4*depth l i ∧ scaleRate k ≤ rank i := by
  have h : ∃ i, k ≤ 4*depth l i := ⟨k,by have := depth_pos hl k; unfold span at this; omega⟩
  let i := Nat.find h
  have hh : k ≤ 4*depth l i := Nat.find_spec h
  have hl' : l < i := by
    by_contra! he
    have := (depth_mono l).monotone he
    omega
  refine ⟨i,?_,hh,sufficient_rate hl hl'.le hh⟩
  have hu : ¬ k ≤ 4*depth l (i-1) := Nat.find_min h (show i-1 < i by omega)
  have hv := depth_step hl (i-1)
  rw [Nat.sub_add_cancel (by omega)] at hv
  omega

end XY.Square.Wake
