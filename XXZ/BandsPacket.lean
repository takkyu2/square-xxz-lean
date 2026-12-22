module

public import XXZ.BandsClear

/-!
# Unpacking a frequency record with two signed polynomial factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def data (z i : ℕ) : ℤ := scalar 88 (if i=0 then 0 else 2^87) z i

theorem data_bounded (z : ℕ) : bounded (data z) := by
  intro i
  have hh : digit 88 z i < 2^88 := Nat.mod_lt _ (by positivity)
  unfold data scalar
  split <;> omega

theorem inv_nonneg (z : ℕ) : 0 ≤ data z 0 := by
  simp [data,scalar]

def verified (z : ℕ) : Bool :=
  check (data z) ((z >>> 968) % 2^768) (z >>> 1736)

theorem verified_sound {z : ℕ} (h : verified z) :
    Majorizes (amounts (data z)) (reads (data z)) :=
  majorizes (data_bounded z) h (inv_nonneg z)

def pinIndex (p : Pin) : ℕ := p.1.val*5+p.2.val

theorem pinIndex_bound (p : Pin) : pinIndex p < 25 := by
  unfold pinIndex
  have := p.1.isLt
  have := p.2.isLt
  omega

def packet (z i : ℕ) := digit 2504 z i

def passes (n z : ℕ) : Bool :=
  (List.range n).all (fun i => verified (packet z i))

theorem passes_sound {z i : ℕ} (hp : passes n z) (hi : i < n) :
    Majorizes (amounts (data (packet z i))) (reads (data (packet z i))) :=
  verified_sound (List.all_eq_true.mp hp i (List.mem_range.mpr hi))

def slotValues (z I : ℕ) (p : Pin) := reads (data (packet z (25*I+pinIndex p)))

def slotRates (z I : ℕ) (p : Pin) := amounts (data (packet z (25*I+pinIndex p)))

theorem certified_tile {z i m n I J : ℕ} {P : Program} (h : passes (25*n) z)
    (hi : i < n) (hu : Above P m I J (slotValues z i)) :
    Admissible P m I J (slotRates z i) := by
  refine ⟨_,hu,fun p => passes_sound h ?_⟩
  have := pinIndex_bound p
  omega

end XY.Square.Bands.Factor
