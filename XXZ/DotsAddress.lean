module

public import XXZ.DotsMatching

/-!
# Injective assignments of abstract spin labels to packed lattice sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def pixel (n : ℕ) : Cell := ((n%32:ℕ)-16,(n/32:ℕ)-16)

theorem pixel_inj : Function.Injective pixel := by
  intro i j h
  simp only [pixel,Prod.mk.injEq,sub_left_inj,Nat.cast_inj] at h
  omega

def slot (p i : ℕ) := Nat.mod (Nat.shiftRight p (Nat.mul 10 i)) 1024

theorem slot_bound (p i) : slot p i < 1024 := Nat.mod_lt _ (by decide)

def picture (p n i : ℕ) := pixel (if i < n then slot p i else 1024+i)

def imageOk : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | p, n+1, bits =>
    let b := Nat.shiftLeft 1 (slot p n)
    Nat.beq (Nat.land bits b) 0 && imageOk p n (Nat.lor bits b)

theorem freshImage {p n bits : ℕ} (h : imageOk p n bits) (i) (hi : i < n) :
    bits.testBit (slot p i) = false := by
  induction n generalizing bits with
  | zero => omega
  | succ n ih =>
    simp only [imageOk,Bool.and_eq_true,Nat.beq_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · have he := congrArg (fun k => Nat.testBit k (slot p i)) h.1
      change ((bits &&& (1 <<< slot p i))).testBit _ = (0:ℕ).testBit _ at he
      simpa [Nat.testBit_and,Nat.testBit_shiftLeft] using he
    · have he := ih h.2 hl
      change (bits ||| (1 <<< slot p n)).testBit _ = _ at he
      rw [Nat.testBit_or] at he
      exact (Bool.or_eq_false_iff.mp he).1

theorem imageInj {p n bits : ℕ} (h : imageOk p n bits) {i j : ℕ}
    (hi : i < n) (hj : j < n) (he : slot p i = slot p j) : i = j := by
  induction n generalizing bits with
  | zero => omega
  | succ n ih =>
    simp only [imageOk,Bool.and_eq_true] at h
    have hs (k) (hk : k < n) : slot p k ≠ slot p n := by
      have hb := freshImage h.2 k hk
      change (bits ||| (1 <<< slot p n)).testBit _ = _ at hb
      intro hh
      simp [hh,Nat.testBit_or,Nat.testBit_shiftLeft] at hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h'|h'
      · exact h'.symm
      · exact False.elim (hs _ h' he.symm)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
    · exact False.elim (hs _ hi' he)
    exact ih h.2 hi' hj'

theorem picture_inj {p n : ℕ} (h : imageOk p n 0) : Function.Injective (picture p n) := by
  intro i j he
  have hk := pixel_inj he
  have hi := slot_bound p i
  have hj := slot_bound p j
  change (if i < n then slot p i else 1024+i) = (if j < n then slot p j else 1024+j) at hk
  split at hk <;> split at hk
  · exact imageInj h (by assumption) (by assumption) hk
  all_goals omega

end XY.Square.Dots
