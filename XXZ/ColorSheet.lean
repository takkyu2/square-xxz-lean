module

public import XXZ.ColorPairing

/-!
# Reading a checked spatial functional as a polynomial of degree at most five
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

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

def sheetOf (G : Index) : Sheet := fun a j =>
  Int.sub (Int.ofNat (Nat.land (Nat.shiftRight (G a) (Nat.mul j 116))
    (2^116-1))) (Int.ofNat (2^115))

def discrepancy (P : Pages) (G : Sheet) :=
  closed ∘ Atlas.join P (Atlas.times (-1) (sections G 6))

def Tallies (l : Terms) (G : Sheet) :=
  ∀ f, suma l f = series G 34560 6 f

theorem matches_sheet {G : Sheet} (h : normalized 540 l P)
    (hc : Verified (discrepancy P G) 0 540) :
    Tallies l G := by
  intro f
  have hz := ((h f).add ((read_sections G 540 6 f (by decide)).mul (-1))).done hc
  push_cast at hz
  rw [neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at hz
  exact hz

def polynomial (G : Sheet) (i : ℕ) (d : ℝ) :=
  ∑ j ∈ range 6, (G i j:ℝ) * d^j

def money (D : Index) (w : World) (G : Sheet) (d : ℝ) :=
  ∑ i ∈ range 34560, polynomial G i d * face D w (idOf i)

theorem Tallies.value {G : Sheet} (h : Tallies l G) (D w d) :
    suma l (mon D w d) = money D w G d := by
  rw [h,series,money]
  refine sum_congr rfl fun i hi => ?_
  have he : idOf i = i :=
    (Nat.and_two_pow_sub_one_eq_mod i 20).trans
      (Nat.mod_eq_of_lt (lt_trans (mem_range.mp hi) (by decide)))
  rw [polynomial,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hb := at_idx D w d j i
  rw [he] at hb
  rw [hb,he,mul_assoc]

def proceedsOf (D : Index) (A : Test) (c e : ℤ) (k : ℕ) (G : Sheet) (w : World) :=
  (1000*((c:ℝ)+4*e*pressureTest w) + money D w G (ratio w) -
    27000*|ratio w-1| * k) / (amountScale:ℝ) - A.cost (ratio w)

def EligibleSheet (D : Index) (A : Test) (q : Bool) (c e : ℤ) (k : ℕ) (G : Sheet) :=
  ∀ {K : ℝ} (hk : 0 < K), 1/3 ≤ K → K ≤ 2 → mainAxis q (1/2) K →
    Claim hk q A.atom (proceedsOf D A c e k G)

theorem Proceeds.sheet {G : Sheet} (h : Proceeds D A q c e k l) (he : Tallies l G) :
    EligibleSheet D A q c e k G := by
  intro K hk hl hu hq
  apply (h hk hl hu hq).replace
  filter_upwards with w _ _
  rw [priceOf,proceedsOf,he.value]

end XY.Square.Dots.Prism
