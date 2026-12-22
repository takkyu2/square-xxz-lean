module

public import XXZ.SleetLayer

/-!
# From an instantaneous spatial average to the first time-space scale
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

variable {D : ℕ} {o : I → Mark L N} [NeZero D]

theorem smear_cost (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hc : 128*t ≤ C) (hy : 0 < y) (he : 3*y * (R+3:ℕ) ≤ 1/8)
    (hd : dt N*β*D ≤ 2*((R+3:ℕ):ℝ)) (h : Tiling D (R+3) o) :
    Cost (Frost.law t K β N) (Crown.moment t K 0 β L)
      (price β L C (3*y*(R+3:ℕ)) + Fintype.card I)
      (fun v => β*volume L*y * (|meanSq ho R v - slideSq ho D (R+3) v| / 2)) := by
  have hw (v : Film L N) : 0 ≤ Frost.law t K β N v := cycle_nn ht hk (dtpos hb N).le v
  have hh := volume_pos L
  have hp (k : Fin D) := blend hw (fun j : Facet.Grid D (R+3) (R+3) =>
    layer_cost (ho:=ho) ht hk hb hc hy he hd h (span L N j) k)
  simp only [uniform_scale] at hp
  refine mixture hw hp (by positivity) fun v => ?_
  rw [← instant_mean,slideSq]
  simp_rw [instant_mild]
  refine (dist_source (fun z => instant_abs v z) (fun (k : Fin D) z => instant_abs v (z+k.val • tick L N))).trans ?_
  apply uniform_le
  intro k
  rw [h.mean]
  exact le_rfl

end XY.Square.Sleet
