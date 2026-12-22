module

public import XXZ.RegionSheet

/-!
# Erasure of homogeneous blocks across a time cut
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

omit [NeZero N] in
theorem UniformOut.remove (h : UniformOut p D v) (he : Even p.x.width)
    (i : Fin N) {χ ψ : p.Blocks → ℝ}
    (hχ : ∀ x, zone p i x ∈ D → χ (zone p i x) = ψ (zone p i x)) :
    sector ho p v i χ = sector ho p v i ψ := by
  rw [sector_sum,sector_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  let f (j) : Site L := (slot p.x.size (a,j),y)
  have hz (j) : zone p i (f j) = (index p.t i,a,index p.y y) := by
    unfold zone f
    simp only [index_eq]
  by_cases ha : zone p i (f 0) ∈ D
  · rw [← hz 0,hχ _ ha]
  have hv (j) : v i (f j) = v i (f 0) :=
    (h i (f 0) _ ha (by rw [hz,hz])).symm
  have hu : ∑ j, point ho v i (f j) = 0 := by
    simp_rw [point,hv]
    rw [← Finset.sum_mul]
    exact (congrArg (· * (Crown.spin (v i (f 0)):ℝ)) (slot_sign ho p.x he a y)).trans
      (zero_mul _)
  change _ * (∑ j, point ho v i (f j)) = _ * (∑ j, point ho v i (f j))
  rw [hu,mul_zero,mul_zero]

theorem UniformOut.advance (h : UniformOut p D v) (hs : StillOut p D v) (he : Even p.x.width)
    (i : Fin N) {χ ψ : p.Blocks → ℝ}
    (hχ : ∀ x, zone p i x ∈ D → χ (zone p i x) = ψ (zone p i x)) :
    (∑ x, χ (zone p i x) * point ho v (i+1) x) =
      ∑ x, ψ (zone p i x) * point ho v (i+1) x := by
  let v' : Film L N := fun j x => if j = i then v (i+1) x else v j x
  have hh : UniformOut p D v' := by
    intro j x y ha hb
    by_cases hj : j = i
    · subst j
      simpa only [v',ite_true] using
        ((hs i x ha).symm.trans ((h i x y ha hb).trans (hs i y (by rwa [← hb]))))
    simp only [v',hj,ite_false]
    exact h _ _ _ ha hb
  simpa only [sector,point,v',ite_true] using hh.remove (ho:=ho) he i hχ

end XY.Square.Region
