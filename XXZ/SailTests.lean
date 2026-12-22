module

public import XXZ.SailFee

/-!
# Both moments with common normalization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

namespace Stock
variable {D : Stock M} {b x y : ℝ}

theorem both_test (h : 2^30 ≤ M.B) (hl : M.legal W H f) (hc : Board.unit+1 ≤ C)
    (hr : D.Recovery y) :
    M.testOn W H f C (fun u => y/2*M.d*∑ z, D.both W H f u z) := by
  refine Port.mix (first_test h hl hc hr true) (first_test h hl hc hr false) ?_
  intro u _
  simp only [both,Fintype.sum_bool,Finset.sum_add_distrib]
  exact le_of_eq (by ring)

theorem defect_test (hh : 0 ≤ C) (hf : D.Frequent x C) :
    M.testOn W H f C (fun u => x*M.d*((D.R:ℝ)^3*(D.defects W u).card)) := by
  refine (Ridge.off M.hw (hf W) (M.layer W H f)).le M.hw (fun _ h => h)
    (fun u _ => sub_le_sub le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (M.cost_nn H)) hh

end Stock

end XY.Square.Sail
