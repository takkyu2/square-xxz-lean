module

public import XXZ.SailColor

/-!
# Summing the two possible tests along a passage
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

variable (D : Stock M) (W : Finset M.r.Blocks) (H : Finset M.p.Blocks)
  (f : M.p.Blocks → Bool)

def one (u : Story L N) (b : Bool) :=
  D.F u (pool M u (picked M W f b u) (openSet M W H f b))

def both (u : Story L N) (z : Mark L N) := ∑ b, D.one W H f u b z

theorem both_nn (u : Story L N) (z : Mark L N) : 0 ≤ D.both W H f u z :=
  sum_nonneg fun _ _ => D.nn ..

variable {D W H f}

theorem both_pass (hp : D.Passage a) (h : M.layer W H f u) :
    Ferry.Supply M.n D.R M.r.parity u (interesting M W H f u)
      (Ferry.red D.q (D.defects W u)) a (D.both W H f u) := by
  intro z hn l hr hs
  let b := M.φ u (Ice.atMark u z)
  have he := (room_of_layer h b).admissible
  refine le_trans (hp u _ he z ?_ l hr ?_) ?_
  · intro hz
    apply hn
    apply mem_filter.mpr
    rw [D.atMark]
    exact ⟨hz,(Shore.inner_at M.s M.a W z).mp (pass_start hs).1⟩
  · intro i hi
    apply of_interest (hs i hi)
    rw [same_record (visit_loop ..)]
  rw [value_sum,value_sum]
  exact sum_le_sum fun i _ =>
    single_le_sum (f:=fun b => D.one W H f u b (visit M.r.parity u z i))
      (fun _ _ => D.nn ..) (mem_univ b)

end Stock

end XY.Square.Sail
