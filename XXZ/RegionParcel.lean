module

public import XXZ.RegionMiss

/-!
# Total charge in block coordinates and a bound on each block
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

def parcel (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N) (i : p.Blocks) :=
  ∑ j : p.Inner, point ho v (p.pos i j).1 (p.pos i j).2

omit [NeZero N] in
theorem parcel_sum (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N) (A : Finset p.Blocks) :
    ∑ i ∈ A, parcel ho p v i = ∑ k, sector ho p v k (take A) := by
  let f (z : Mark L N) := take A (zone p z.1 z.2)*point ho v z.1 z.2
  have hh : ∑ z, f z = ∑ k, sector ho p v k (take A) := Fintype.sum_prod_type f
  rw [← hh,← Equiv.sum_comp (Sleet.panel p.t.size p.x.size p.y.size) f,Fintype.sum_prod_type]
  have he (i : p.Blocks) (j : p.Inner) :
      f (Sleet.panel p.t.size p.x.size p.y.size (i,j)) =
        take A i * point ho v (p.pos i j).1 (p.pos i j).2 := by
    change take A (zone p (p.pos i j).1 (p.pos i j).2) * _ = _
    rw [zone_pos]; rfl
  simp only [he,← Finset.mul_sum]
  simp only [take,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show univ.filter (· ∈ A) = A by ext; simp]
  rfl

omit [NeZero N] in
theorem parcel_bound (ho : 2 ∣ L+3) (p : Layout L N) (v : Film L N) (i : p.Blocks) :
    |parcel ho p v i| ≤ Fintype.card p.Inner := by
  have hh (j : p.Inner) : |point ho v (p.pos i j).1 (p.pos i j).2| ≤ 1 := by
    unfold point Crown.sign Crown.spin
    split_ifs <;> norm_num
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s:=univ) (fun j _ => hh j)

end XY.Square.Region
