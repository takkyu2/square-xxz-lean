module

public import XXZ.SleetShift

/-!
# No entropy loss in passing to sliding averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {D : ℕ} {o : I → Mark L N} {w : Film L N → ℝ} {q : Mark L N}

theorem Tiling.mean (h : Tiling D R o) (f : Mark L N → ℝ) :
    uniform f = uniform (fun j : Facet.Grid D R R =>
      uniform (fun i => f (o i + span L N j))) := by
  rw [via (h.perm 0),uniform_outer]
  simp only [h.eval,add_zero]

theorem slide_cost (hw : ∀ v, 0 ≤ w v) (hz : 0 ≤ Z)
    (h : Tiling D R o) (hd : Drift w Z c ho a q) [NeZero D] [NeZero R] :
    Cost w Z (c + Fintype.card I) (fun v => a *
      uniform (fun z => |mild ho D R v z - mild ho D R v (z+q)|)) := by
  have hh := blend hw (fun j : Facet.Grid D R R => throughout hw hz h hd (span L N j))
  refine hh.le hw fun v => ?_
  rw [h.mean,uniform_scale]
  exact le_rfl

theorem dist_mean {f g : J → ℝ} (hf : ∀ j, |f j| ≤ 1) (hg : ∀ j, |g j| ≤ 1) :
    |uniform (fun j => f j ^ 2) - uniform (fun j => g j ^ 2)| / 2 ≤
      uniform (fun j => |f j-g j|) := by
  rw [div_le_iff₀ (by norm_num),mul_comm _ (2:ℝ),← uniform_scale,← uniform_sub]
  exact (uniform_abs _).trans (uniform_le fun j => sq_dist (hf j) (hg j))

end XY.Square.Sleet
