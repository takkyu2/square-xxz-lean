module

public import XXZ.PrismLipschitz

/-!
# A computable bound on variation of the singlet moment functional
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Ledger Bands.Spins Bands.Factor

variable {D : Index} {C T : Chart} {M : Moments} {a b : ℝ} {r s : ℤ} {v : Cell}

def feeFor (f : ℕ → ℤ) (x : Item) :=
  (amount x f).natAbs * (2000 * slope x.plane + 1000 * slope x.axis)

def changeCost (f : ℕ → ℤ) (l : List Item) := Dots.total l (feeFor f)

theorem change_control (x : Item) (h : x.sound D) (f) :
    ∀ᶠ w in large, ∀ d, 0 ≤ d → d ≤ 1.001 →
    |suma (prod (amount x f) (adjust x 1000)) (mon D w d)| ≤
      (feeFor f x:ℝ)*(1.005*|d-1|) := by
  filter_upwards with w d hd hu
  have hp := slope_term D w hd hu x.plane h.2.2.2.2.2.1
  have hz := slope_term D w hd hu x.axis h.2.2.2.2.2.2
  have he : suma (adjust x 1000) (mon D w d) =
      2000*(suma x.plane (mon D w d) - suma x.plane (mon D w 1)) +
      1000*(suma x.axis (mon D w d) - suma x.axis (mon D w 1)) := by
    simp only [adjust,plus_sum,prod_sum,flatten_sum]
    push_cast
    ring
  rw [prod_sum,he,abs_mul,feeFor]
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2000),abs_of_pos (by norm_num : (0:ℝ)<1000),
    add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) (mul_le_mul_of_nonneg_left hz (by norm_num))

theorem Library.control {l : List Item} (h : Library D l) (f) :
    ∀ᶠ w in large, ∀ d, 0 ≤ d → d ≤ 1.001 →
    |suma (totalChange l 1000 f) (mon D w d)| ≤ (changeCost f l:ℝ)*(1.005*|d-1|) := by
  induction l with
  | nil => simp [suma,totalChange,changeCost]
  | cons x l ih =>
    filter_upwards [change_control x (h x List.mem_cons_self) f,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))] with w hx hl d hd hu
    rw [totalChange,List.flatMap_cons,plus_sum,changeCost,total_cons,Nat.cast_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hx d hd hu) (hl d hd hu))

end XY.Square.Dots.Prism
