module

public import XXZ.RegionParcel

/-!
# Net charge can be carried only by time-spanning components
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

variable {D : Finset p.Blocks}

def amount (p : Layout L N) (D : Finset p.Blocks) :=
  Tracks.mass (Tracks.chunks (move p) D p.t.count)

theorem total_charge (h : UniformOut p D v) (he : Even p.x.width) (hv : Crown.Valid u v) :
    ∑ i ∈ D, parcel ho p v i = N * (2*particle (dye ho (v 0))) := by
  have hh (k : Fin N) : particle (dye ho (v k)) = particle (dye ho (v 0)) :=
    fixed_particle ((valid_iff ho u v).mpr hv) k
  rw [parcel_sum]
  simp_rw [supported h he,hh]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem total_bound (h : UniformOut p D v) (hs : StillOut p D v)
    (he : Even p.x.width) (hv : Crown.Valid u v) :
    (N:ℝ) * (2*|particle (dye ho (v 0))|) ≤ Fintype.card p.Inner * (amount p D:ℝ) := by
  have hu (A : Finset p.Blocks) (ha : Tracks.Piece (move p) D A) (hl : A.card < p.t.count) :
      ∑ i ∈ A, parcel ho p v i = 0 := by
    rw [parcel_sum]
    exact sum_eq_zero fun i _ => short_zero ha h hs he hv hl i
  have hw := Tracks.long_mass (move_sym p) D (parcel ho p v) hu (parcel_bound ho p v)
  rw [total_charge h he hv,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),abs_of_pos
    (by norm_num : (0:ℝ)<2)] at hw
  exact hw

end XY.Square.Region
