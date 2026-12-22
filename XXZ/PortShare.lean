module

public import XXZ.PortMix

/-!
# Splitting the field cost between selected loops and three error terms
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

def field (M : Board L N) (a : ℝ) (u : Story L N) :=
  2*(M.β*(a/4*M.d)*Ridge.extreme M.r.parity u)

theorem share (h : 2^30 ≤ M.B) (hc : M.legal W H f) (h₀ : M.layer W H f u)
    (hC : Board.unit ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : M.testOn W H f C (fun u => a*M.d*M.load W f u)) :
    M.testOn W H f C (field M a) := by
  have hl : M.testOn W H f C (fun u => a*M.d*M.left W f u) :=
    valid_test h (edge_cost hc _) (test_nn M _) hC ha'
  have hr : M.testOn W H f C (fun u => a*M.d*M.right W f u) :=
    valid_test h (edge_cost hc _) (test_nn M _) hC ha'
  have hg : M.testOn W H f C (fun u => a*M.d*M.gap W f u) :=
    valid_test h (gap_cost hc h₀) (test_nn M _) hC ha'
  refine mix (mix (K:=fun u => a*M.d/2*(M.load W f u + M.left W f u)) hs hl
    (fun _ _ => le_of_eq (by ring)))
    (mix (K:=fun u => a*M.d/2*(M.right W f u + M.gap W f u)) hr hg
    (fun _ _ => le_of_eq (by ring))) ?_
  intro v hv
  unfold field
  have := M.scene.hd
  linear_combination (a*M.d/2)*charge hv

end XY.Square.Port
