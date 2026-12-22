module

public import XXZ.SleetSign

/-!
# Axis fields with arbitrary signs at all time-space marks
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

def mark (ho : 2 ∣ L+3) (v : Film L N) (m : Mark L N) := reading ho m.2 (v m.1)

def diff (ho : 2 ∣ L+3) (q : Mark L N) (v : Film L N) (m : Mark L N) :=
  mark ho v m - mark ho v (m+q)

def east (L N : ℕ) [NeZero N] (b : Bool) : Mark L N := (0,project L (step b))
def tick (L N : ℕ) [NeZero N] : Mark L N := (1,0)

def axis (y : ℝ) (b : Bool) (d : Site L → Bool) (e : Edge L) :=
  if b = e.2 then y * Facet.val (d e.1) else 0

theorem force_axis (ho : 2 ∣ L+3) (b : Bool) (d : Site L → Bool) (y : ℝ)
    (σ : Config (Site L)) :
    force ho (axis y b d) σ =
      y * ∑ x, Facet.val (d x) * (reading ho x σ - reading ho (x + project L (step b)) σ) := by
  rw [force,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  cases b <;> simp [axis,tip,mul_assoc]

theorem axis_norm (b : Bool) (d : Site L → Bool) (y : ℝ) :
    ∑ e, (axis y b d e)^2 = volume L * y^2 := by
  have hh (x : Site L) : ∑ a : Bool, axis y b d (x,a) ^ 2 = y^2 := by
    cases b <;> cases h : d x <;> simp [axis,h,Facet.val]
  rw [Fintype.sum_prod_type]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,volume]

theorem axis_pair (ho : 2 ∣ L+3) (b : Bool) (d : Mark L N → Bool)
    (y β : ℝ) (v : Film L N) :
    dt N * β * ∑ i, force ho (axis y b (fun x => d (i,x))) (v i) =
      β*volume L * y * signed d (diff ho (east L N b) v) := by
  simp only [signed,uniform,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Fintype.sum_prod_type,diff,east,mark,Prod.fst_add,Prod.snd_add,add_zero,
    force_axis,← Finset.mul_sum]
  rw [show ((Fintype.card (Coord L):ℝ)*Fintype.card (Coord L)) = volume L by
    unfold volume Site; rw [Fintype.card_prod,Nat.cast_mul]]
  have hp := volume_pos L
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold dt
  field_simp

end XY.Square.Sleet
