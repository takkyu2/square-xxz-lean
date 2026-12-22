module

public import XXZ.ColorEntry
public import XXZ.CohortBond

/-!
# Substitution of checked Pauli rows in the invariant certificate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {a : Product} {r : ℤ} {p : ℕ → Cell}

abbrev Matches (D : Index) (B : Handbook) := CheckedRows D B (fun k w => moment w (unpack k))

open Atlas

def matchLine (B : Handbook) (E : Index) (s : Slice) (k : ℕ) : ℕ → Page
  | 0 => none
  | j+1 =>
    let i := Nat.add (s.offset k) j
    let v := fetch B i (page E k (Nat.land (s.labels i) 511))
    Prism.join (v.times (s.terms i)) (matchLine B E s k j)

def matchGroup (B : Handbook) (E : Index) (s : Slice) : ℕ → Page
  | 0 => none
  | k+1 => Prism.join (matchLine B E s k (Atlas.span s k)) (matchGroup B E s k)

theorem matchLine_ok {B : Handbook} (h : Matches D B) (E s k j) :
    Valid D (matchLine B E s k j) (fun w _ => subtotal E s w k j) := by
  induction j with
  | zero => exact Valid.none _
  | succ j ih => exact ((CheckedRows.fetch_ok h _ _).times _).join ih

theorem matchGroup_ok {B : Handbook} (h : Matches D B) (E s k) :
    Valid D (matchGroup B E s k) (fun w _ => heldValue E k s w) := by
  induction k with
  | zero => simpa [matchGroup,heldValue] using Valid.none D
  | succ k ih =>
    simp only [matchGroup,heldValue,sum_range_succ,add_comm (∑ i ∈ range k, _)]
    exact (matchLine_ok h E s k (Atlas.span s k)).join ih

end XY.Square.Dots.Prism
