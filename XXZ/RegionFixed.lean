module

public import XXZ.RegionMotion

/-!
# Conservation of the charge carried by each connected component of exceptional blocks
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

variable {D A : Finset p.Blocks}

theorem sector_step (ha : Tracks.Piece (move p) D A) (h : UniformOut p D v)
    (hs : StillOut p D v) (he : Even p.x.width) (hv : Crown.Valid u v) (i : Fin N) :
    sector ho p v i (take A) = sector ho p v (i+1) (take A) := by
  rw [← crossing ha h hs he]
  by_cases hh : v i = v (i+1)
  · simp only [sector,point,hh]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hh
  let b := take A (zone p i x)
  have hz (y : Site L) :
      take A (zone p i y)*point ho v i y - take A (zone p i y)*point ho v (i+1) y =
        b * (point ho v i y-point ho v (i+1) y) := by
    by_cases hy : v i y = v (i+1) y
    · simp [point,hy]
    rw [← mul_sub,← support_same ha hs hv i hx hy]
  have hq (j : Fin N) : ∑ y, point ho v j y = 2*particle (paint ho v 0) := by
    have heq := sector_full ho p v j
    simp only [sector,one_mul] at heq
    exact heq.trans (congrArg (fun z => 2*z) (fixed_particle ((valid_iff ho u v).mpr hv) j))
  rw [sector,← sub_eq_zero,← sum_sub_distrib]
  simp_rw [hz]
  rw [← Finset.mul_sum,sum_sub_distrib,hq,hq,sub_self,mul_zero]

theorem sector_fixed (ha : Tracks.Piece (move p) D A) (h : UniformOut p D v)
    (hs : StillOut p D v) (he : Even p.x.width) (hv : Crown.Valid u v) (i : Fin N) :
    sector ho p v i (take A) = sector ho p v 0 (take A) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ,← sector_step ha h hs he hv,ih]

end XY.Square.Region
