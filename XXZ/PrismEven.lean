module

public import XXZ.PrismIndex

/-!
# Symmetry reduction in the even part and the corner of the Brillouin zone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

def evenR (C : Chart) (k : ℕ) :=
  Spins.collect (fun (i : ℕ) => Spins.collect
    (fun (j : ℕ) => cash (2*k) (i,j) (C k i j)) (List.range 26)) (List.range 26)

theorem even_ok (h : symmetric M) (C : Chart) (k) :
    Means (slotVal M) (evenR C k) (evenSum C M k) := by
  rw [evenR,evenSum,← total_range]
  apply sum_ok
  intro i _
  rw [← total_range]
  exact sum_ok _ _ _ (fun _ _ => cash_value h _ _ _)

def totalEven (C : Chart) :=
  sumR (sumR (evenR C 0) (evenR C 1)) (evenR C 2)

theorem even_total (h : symmetric M) (C : Chart) :
    Means (slotVal M) (totalEven C) (evenPart C M) :=
  ((even_ok h C 0).add (even_ok h C 1)).add (even_ok h C 2)

def alt (z : Cell) := Dots.sign (decide ((z.1+z.2)%2 = 1))

theorem alt_stagger (z : Cell) : (alt z:ℝ) = stagger z := by
  rw [alt,Dots.sign,stagger]
  by_cases h : Even (z.1+z.2)
  · rw [h.neg_one_zpow]
    simp [Int.even_iff.mp h]
  have ho := Int.not_even_iff_odd.mp h
  rw [ho.neg_one_zpow]
  simp [Int.odd_iff.mp ho]

theorem corner_alt (z : Cell) : Bands.basis z 1 1 = (alt z:ℝ) := by
  have he (i : ℤ) : harm i 1 = (-1:ℝ)^i := by
    rw [harm,mul_one,mul_comm,Real.cos_int_mul_pi]
  rw [Bands.basis,alt_stagger,stagger,zpow_add₀ (by norm_num),he,he]
  ring

end XY.Square.Dots.Prism
