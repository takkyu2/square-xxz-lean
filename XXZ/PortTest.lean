module

public import XXZ.PortCharge

/-!
# A single budget for the three charge tests and the inverse count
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

namespace Board
variable (M : Board L N) (H : Finset M.p.Blocks)

def bill := Bank.fee L M.B (3*H.card)
def amp := (1/(M.B:ℝ))/2
def pay (F : Story L N → ℝ) :=
  Sleet.Cost M.weight M.norm (M.bill H) (fun u => M.amp * F u)

end Board

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem edge_cost (hc : M.legal W H f) (g : M.q.Blocks → Bool) :
    M.pay H (M.edgeTest W f g) :=
  rim_cost M.scene (M.round W f) (Bay.area_le hc) g

theorem gap_cost (hc : M.legal W H f) (h : M.layer W H f u) :
    M.pay H (M.gap W f) :=
  fine_cost M.scene (M.round W f) ((M.safe u).regular h.2.2 h.1 (M.round W f)) (Bay.area_le hc)

theorem offers_cost (hc : M.legal W H f) :
    Sleet.Cost M.weight M.norm (M.bill H)
      (fun v => M.B/(2:ℝ)^30 * (M.inventory W f v).card) := by
  obtain ⟨r,hr⟩ := M.eighth
  exact Bank.offers_cost M.scene (M.round W f) (Bay.area_le hc) hr

end XY.Square.Port
