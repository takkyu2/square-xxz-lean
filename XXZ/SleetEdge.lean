module

public import XXZ.SleetPrefix

/-!
# The field that tests an instantaneous spatial window against a delayed copy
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

variable {D : ℕ} {o : I → Mark L N}

def shortField (h : Tiling D R o) (z : Mark L N) (k : Fin D) (d : I → Bool) (m : Mark L N) :=
  if ((h.perm z).symm m).2.1.val < k.val then Facet.val (d ((h.perm z).symm m).1) else 0

def shortChange (ho : 2 ∣ L+3) (R : ℕ) (o : I → Mark L N) (z : Mark L N)
    (k : Fin D) (v : Film L N) (i : I) :=
  instant ho R v (o i+z) - instant ho R v (o i+z+k.val • tick L N)

theorem short_value (ho : 2 ∣ L+3) (h : Tiling D R o) (z : Mark L N) (k : Fin D)
    (d : I → Bool) (v : Film L N) :
    uniform (fun m => shortField h z k d m * diff ho (tick L N) v m) =
      signed d (shortChange ho R o z k v) / D := by
  rw [via (h.perm z),signed,div_mean]
  simp only [shortField,Equiv.symm_apply_apply]
  apply congrArg uniform
  funext i
  simp only [h.eval,ite_mul,zero_mul,← mul_ite_zero,uniform_scale,short_diff,shortChange,
    mul_div_assoc]

theorem short_flux [NeZero D] (ho : 2 ∣ L+3) (h : Tiling D R o) (z : Mark L N) (k : Fin D)
    (d : I → Bool) (β y : ℝ) (v : Film L N) :
    flux ho (fun m => dt N*β*D*y * shortField h z k d m) v =
      β*volume L*y*signed d (shortChange ho R o z k v) := by
  have he := short_value ho h z k d v
  rw [uniform,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← volume] at he
  unfold flux
  simp_rw [mul_assoc (dt N*β*D*y),← Finset.mul_sum]
  have hp := volume_pos L
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  unfold dt
  rw [(div_eq_iff (by positivity)).mp he]
  field_simp

end XY.Square.Sleet
