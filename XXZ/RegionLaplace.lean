module

public import XXZ.RegionPad

/-!
# From a simultaneous block bound to an exponentially small correction to the trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {n B : ℕ} [NeZero B] {h : ℝ}

def sparse (t K β : ℝ) (p : Layout L N) (G : ∀ u : Story L N, p.Blocks → Component u) :=
  Rare (Crown.weight t K (Disk.dt N * β)) (Crown.moment t K 0 β L) cost
    (fun i u => suspect p u (G u) i)

theorem laplace (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hp : Fits p n B) (hr : Tempo β N n) (he : Even B) (hn : 4 ≤ p.t.count)
    (hh : |h| ≤ 1/(B:ℝ)^3) {G : ∀ u : Story L N, p.Blocks → Component u}
    (hs : sparse t K β p G) :
    Crown.tiled t K h β L N ≤ Crown.moment t K 0 β L *
      Real.exp (Fintype.card p.Blocks * (2*Real.exp (-(p.t.count:ℝ)))) := by
  let W : Story L N → ℝ := Crown.weight t K (Disk.dt N*β) (L:=L)
  have hw (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk (Frost.dtpos hb N) u).le
  have hz := (Crown.moment_pos t K 0 β L).le
  let D := fun u => rawSet p u (G u)
  have hd : Rare W (Crown.moment t K 0 β L) cost (fun i u => i ∈ D u) :=
    hs.restrict hw hz le_rfl (fun _ _ hu => (mem_filter.mp hu).2)
  rw [tiled_twist p.parity]
  apply Tracks.exponential (move_sym p) hw hz (pad_rare hw hz hd)
  intro u
  exact mul_le_mul_of_nonneg_left (tilt hp hr hb he hn hh (G u)) (hw u)

end XY.Square.Region
