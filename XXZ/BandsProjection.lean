module

public import XXZ.BandsForms

/-!
# Certifying the frequency contribution of a whole reflection matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Rays

open Finset Factor Ledger Dots

variable {L n m i j u v : ℕ} {t K a b : ℝ} {ψ : Wave (Site L)} {F : Harmonics} {k : Slot}

def reflectionBill (n : ℕ) (b : Bool) (A : Rows) :=
  gather (fun i => gather (fun j => mulR (2*inner A i j) (duo n b i j)) 35) 35

def contribution (n : ℕ) (b : Bool) (A : Rows) (F : Harmonics) :=
  4 * ∑ p ∈ range 16, rowForm n b (fun i : Fin 35 => atPoint i)
    (fun i => component A p i) F

theorem contribution_eq (n : ℕ) (b : Bool) (A : Rows) (F : Harmonics) :
    contribution n b A F = ∑ i ∈ range 35, ∑ j ∈ range 35,
      ((2 * inner A i j:ℤ):ℝ) * (2 * stripe n b F (atPoint i) (atPoint j)) := by
  simp only [contribution,rowForm,Bands.form,Int.cast_mul,Int.cast_ofNat,inner_eq,
    ← Fin.sum_univ_eq_sum_range _ 35]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem means_reflect (hf : SquareSym F) (hn : n ≤ 2) (b : Bool) (A : Rows) :
    Means (readH F) (reflectionBill n b A) (contribution n b A F) := by
  rw [contribution_eq]
  apply means_gather
  intro i hi
  apply means_gather
  intro j hj
  exact (means_duo hf hn b hi hj).mul _

def level (k : Slot) := if k.val < 3 then k.val else 0

theorem level_le (k : Slot) : level k ≤ 2 := by
  unfold level
  split <;> omega

def posted (k : Slot) (A B : Rows) :=
  mulR ((-1:ℤ)^(level k)) (sumR (reflectionBill (level k) false A) (reflectionBill (level k) true B))

def credit (k : Slot) (A B : Rows) (F : Harmonics) :=
  (-1:ℝ)^(level k) * (contribution (level k) false A F + contribution (level k) true B F)

theorem means_credit (hf : SquareSym F) (k : Slot) (A B : Rows) :
    Means (readH F) (posted k A B) (credit k A B F) := by
  have h := ((means_reflect hf (level_le k) false A).add
    (means_reflect hf (level_le k) true B)).mul ((-1:ℤ)^(level k))
  simpa only [posted,credit,Int.cast_pow,Int.cast_neg,Int.cast_one] using h

end XY.Square.Bands.Rays
