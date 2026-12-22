module

public import XXZ.BandsNote

/-!
# Checking a lower-triangular row of tiles, including the diagonal once
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

def books (n : ℕ) (Q : Rows) := ∀ I, Within n I → Cached n I (Q I)

def checkTile (n I J : ℕ) (Q A E : Rows) (z : ℕ) : Bool :=
  decide (0 < bottom n I J) && decide (0 < topGap n I J) &&
    audit E z 0 (rowWest A (Q I)) (rowEast (Q J)) && Factor.batch 25 z

def lineItem (n I J : ℕ) (Q : Rows) (z : ℕ) := subtotal n I J (Q I) (Q J) z 0

theorem Within.lower {I J : ℕ} (hi : Within n I) (hj : J ≤ I) : Within n J := by
  unfold Within at *
  omega

theorem tile_checked {C : Chart} {Q A E : Rows} {z : ℕ} (hq : books n Q)
    (ha : Paired C A) (he : Funded C n E) (hi : Within n I) (hp : 0 < I) (hj : J ≤ I)
    (hv : checkTile n I J Q A E z) :
    Recorded (program C) n I J (lineItem n I J Q z) := by
  simp only [checkTile,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hl,ht⟩,hra⟩,hg⟩ := hv
  have hy := Within.lower hi hj
  have hx := hq _ hi
  have hz := hq _ hy
  have hh := respects_of_audit ha hi hy (hx.west _) hz.east hra
  refine note_of_tile hi hy (lt_of_lt_of_le hp (le_max_left ..)) hl ht hx hz he hh ?_
  intro p
  have h := List.all_eq_true.mp hg _ (List.mem_range.mpr (pinIndex_bound p))
  simpa only [raw_eq,tokens,Factor.packet,Nat.mul_zero,Nat.zero_add] using quick_sound h

def factorAt (I J : ℕ) := if I = J then 1 else (2:ℕ)

def rowTotal (I : ℕ) (R : ℕ → Note) := ∑ j ∈ range (I+1), factorAt I j • R j

def RowPaid (P : Program) (n I : ℕ) (v : Note) :=
  ∃ f : ℕ → Note, (∀ J ≤ I, Recorded P n I J (f J)) ∧ v = rowTotal I f

def weighted (I : ℕ) (R : ℕ → Note) :=
  (isum (I+1) (fun j => (factorAt I j:ℤ)*(R j).1),
   isum (I+1) (fun j => (factorAt I j:ℤ)*(R j).2))

theorem weighted_eq (I : ℕ) (R : ℕ → Note) : weighted I R = rowTotal I R := by
  ext <;> simp only [weighted,isum_eq,rowTotal,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd] <;> simp only [nsmul_eq_mul]

def rowTest (n I : ℕ) (Q A E Z : Rows) (v : Note) :=
  (List.range (I+1)).all (fun J => checkTile n I J Q A E (Z J)) &&
    (weighted I (fun J => lineItem n I J Q (Z J)) == v)

theorem row_checked {C : Chart} {Q A E Z : Rows} {v : Note}
    (hq : books n Q) (ha : Paired C A) (he : Funded C n E) (hi : Within n I)
    (hp : 0 < I) (hv : rowTest n I Q A E Z v) :
    RowPaid (program C) n I v := by
  simp only [rowTest,Bool.and_eq_true,beq_iff_eq,weighted_eq,List.all_eq_true,List.mem_range] at hv
  exact ⟨_,fun J hj => tile_checked hq ha he hi hp hj (hv.1 J (Nat.lt_succ_of_le hj)),hv.2.symm⟩

end XY.Square.Bands.Ledger
