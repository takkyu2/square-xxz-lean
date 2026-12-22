module

public import XXZ.KiteSnap

/-!
# Time displacements varying from block to block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Sleet Frost Disk Walls
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : ℕ} {o : I → Mark L N}

def fieldAt (h : Tiling D R o) (z : Mark L N) (k : I → Fin D) (d : I → Bool) (m : Mark L N) :=
  if ((h.perm z).symm m).2.1.val < (k ((h.perm z).symm m).1).val then Facet.val (d ((h.perm z).symm m).1) else 0

def changeOn (ho : 2 ∣ L+3) (R : ℕ) (o : I → Mark L N) (z : Mark L N)
    (k : I → Fin D) (v : Film L N) (i : I) :=
  instant ho R v (o i+z) - instant ho R v (o i+z+ (k i).val • tick L N)

theorem field_value (ho : 2 ∣ L+3) (h : Tiling D R o) (z : Mark L N) (k : I → Fin D)
    (d : I → Bool) (v : Film L N) :
    uniform (fun m => fieldAt h z k d m * Sleet.diff ho (tick L N) v m) =
      signed d (changeOn ho R o z k v) / D := by
  rw [via (h.perm z),signed,div_mean]
  simp only [fieldAt,Equiv.symm_apply_apply]
  apply congrArg uniform
  funext i
  simp only [h.eval,ite_mul,zero_mul,← mul_ite_zero,uniform_scale,short_diff,changeOn,
    mul_div_assoc]

theorem field_flux [NeZero D] (ho : 2 ∣ L+3) (h : Tiling D R o) (z : Mark L N) (k : I → Fin D)
    (d : I → Bool) (β y : ℝ) (v : Film L N) :
    Sleet.flux ho (fun m => dt N*β*(D:ℝ)*y * fieldAt h z k d m) v =
      β*volume L*y*signed d (changeOn ho R o z k v) := by
  have he := field_value ho h z k d v
  rw [uniform,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← volume] at he
  unfold Sleet.flux
  simp_rw [mul_assoc (dt N*β*(D:ℝ)*y),← Finset.mul_sum]
  have hp := volume_pos L
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  unfold dt
  rw [(div_eq_iff (by positivity)).mp he]
  field_simp

end XY.Square.Kite
