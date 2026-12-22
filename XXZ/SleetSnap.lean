module

public import XXZ.SleetDouble

/-!
# Instantaneous windows at the finest spatial scale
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

def flat (L N : ℕ) [NeZero N] (j : Fin R × Fin R) :=
  offset L N 0 j.1.val j.2.val

def instant (ho : 2 ∣ L+3) (R : ℕ) (v : Film L N) (z : Mark L N) :=
  uniform (fun j : Fin R × Fin R => mark ho v (z + flat L N j))

theorem flat_time (L N : ℕ) [NeZero N] {D : ℕ} (j : Facet.Grid D R R) :
    span L N j = j.1.val • tick L N + flat L N j.2 := by
  simp only [span,flat,offset,zero_smul,zero_add,add_assoc]

theorem instant_abs [NeZero R] (v : Film L N) (z : Mark L N) :
    |instant ho R v z| ≤ 1 := norm_one fun _ => (read_abs _ _ _).le

theorem instant_mild (ho : 2 ∣ L+3) (D R : ℕ) (v : Film L N) (z : Mark L N) :
    mild ho D R v z =
      uniform (fun i : Fin D => instant ho R v (z+i.val • tick L N)) := by
  rw [mild,take_product]
  simp only [flat_time,← add_assoc,instant]

theorem instant_square (ho : 2 ∣ L+3) (R : ℕ) (v : Film L N) (z : Mark L N) :
    instant ho (R+3) v z = Frost.block ho (Square.square R) z.2 (v z.1) := by
  unfold instant uniform Frost.block
  rw [← Finset.attach_eq_univ, Finset.sum_attach (Square.square R)
    (fun x => reading ho (shiftMap L z.2 x) (v z.1)),Square.square,Finset.sum_map,card_map,card_univ]
  simp only [mark,flat,offset_eq,zero_smul,Prod.fst_add,Prod.snd_add,add_zero,shiftMap,project,
    Function.Embedding.coeFn_mk,Int.cast_natCast]
  rfl

theorem instant_mean (ho : 2 ∣ L+3) (R : ℕ) (v : Film L N) :
    uniform (fun z => instant ho (R+3) v z ^ 2) = meanSq ho R v := by
  simp only [instant_square,uniform,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,meanSq,slabSum,volume,dt]
  ring

end XY.Square.Sleet
