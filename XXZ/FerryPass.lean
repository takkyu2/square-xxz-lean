module

public import XXZ.FerryInteresting

/-!
# A condition propagated to all the nested passages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def pass (ho : 2 ∣ L+3) (u : Story L N) (P : Mark L N → Prop) (z : Mark L N) (l : ℕ) :=
  ∀ i ≤ l, P (visit ho u z i)

theorem subpass {P : Mark L N → Prop} {i j l : ℕ}
    (h : pass ho u P z l) (he : i+j ≤ l) :
    pass ho u P (visit ho u z i) j :=
  fun k hk => by rw [← visit_add]; exact h _ (by omega)

def Supply (n R : ℕ) (ho : 2 ∣ L+3) (u : Story L N) (P : Mark L N → Prop)
    (X : Mark L N → Prop) (a : ℝ) (F : Mark L N → ℝ) :=
  ∀ z, ¬X z → ∀ l, Run n R ho u z l → pass ho u P z l → a*R ≤ value ho u z l F

theorem pass_start {P : Mark L N → Prop} {l : ℕ} (h : pass ho u P z l) : P z :=
  h 0 (Nat.zero_le _)

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem visit_mark (h : M.layer W H f u) (hz : mark M W f u z ≠ 0)
    (hn : loc M.p z ∉ Dike.around M.p H) (hr : R ≤ M.B)
    (i : ℕ) (hi : Tide.box M.n R (drift M.r.parity u z i)) :
    mark M W f u (visit M.r.parity u z i) = mark M W f u z ∧
      interesting M W H f u (visit M.r.parity u z i) := by
  refine mark_near h hz hn (visit_loop ..).symm ?_
  rw [← Tide.shifted M.r.parity u z i]
  exact close_bound M.scene.fine (hi.mono hr) z

end XY.Square.Ferry
