module

public import XXZ.RegionEven

/-!
# Charge within a selection of blocks on a time slice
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

def point (ho : 2 ∣ L+3) (v : Film L N) (i : Fin N) (x : Site L) : ℝ :=
  (Crown.sign ho x:ℝ)*Crown.spin (v i x)

def sector (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N)
    (i : Fin N) (χ : p.Blocks → ℝ) :=
  ∑ x, χ (zone p i x) * point ho v i x

def UniformOut (p : Layout L N) (D : Finset p.Blocks) (v : Film L N) :=
  ∀ i x y, zone p i x ∉ D → zone p i x = zone p i y → v i x = v i y

def StillOut (p : Layout L N) (D : Finset p.Blocks) (v : Film L N) :=
  ∀ i x, zone p i x ∉ D → v i x = v (i+1) x

omit [NeZero N] in
theorem sector_full (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N) (i : Fin N) :
    sector ho p v i (fun _ => 1) = 2 * particle (dye ho (v i)) := by
  rw [sector,signed_particle]
  simp only [point,Int.cast_sum,Int.cast_mul,one_mul]

omit [NeZero N] in
theorem sector_sum (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N) (i : Fin N)
    (χ : p.Blocks → ℝ) :
    sector ho p v i χ =
      ∑ y : Coord L, ∑ a : Fin p.x.count, χ (index p.t i,a,index p.y y) *
        ∑ j, point ho v i (slot p.x.size (a,j),y) := by
  rw [sector,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine Eq.trans (Equiv.sum_comp (slot p.x.size)
    (fun x => χ (zone p i (x,y)) * point ho v i (x,y))).symm ?_
  rw [Fintype.sum_prod_type]
  simp only [zone,index_eq,Finset.mul_sum]

end XY.Square.Region
