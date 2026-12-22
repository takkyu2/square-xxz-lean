module

public import XXZ.BandsRays

/-!
# Temporal Gram factors in the reflection-adapted cosine and sine bases
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Rays

open Finset Factor Ledger Dots

variable {L n m i j u v : ℕ} {t K a b : ℝ} {ψ : Wave (Site L)} {F : Harmonics} {k : Slot}

def format : SquareBand.Gram.Format := ⟨32,72,16,[⟨16,32,0⟩]⟩

def inner (A : Rows) (i j : ℕ) : ℤ :=
  SquareBand.Gram.dot 32 72 16 (format.fast 4 (A i)) (format.fast 4 (A j))

def component (A : Rows) (p i : ℕ) :=
  (SquareBand.Gram.entry 32 (format.raw 4 (A i)) p:ℝ)

theorem inner_eq (A : Rows) (i j : ℕ) :
    (inner A i j:ℝ) = ∑ p ∈ range 16, component A p i * component A p j := by
  have h : format.ready 4 := by decide
  have e : inner A i j =
      ∑ p ∈ range 16, SquareBand.Gram.entry 32 (format.raw 4 (A i)) p *
        SquareBand.Gram.entry 32 (format.raw 4 (A j)) p := format.dot_eq h (A i) (A j)
  simp only [e,Int.cast_sum,Int.cast_mul,component]

def atPoint (i : ℕ) : Bands.Note := (i/7,i%7)
def horiz (n i j : ℕ) := 1+2*n+i/7+j/7
def distY (i j : ℕ) := i%7-j%7 + (j%7-i%7)
def sumY (i j : ℕ) := i%7+j%7

def duo (n : ℕ) (b : Bool) (i j : ℕ) :=
  sumR (monomial (address (horiz n i j) (distY i j)) 1)
    (monomial (address (horiz n i j) (sumY i j)) (if b then -1 else 1))

theorem means_duo (hf : SquareSym F) (hn : n ≤ 2) (b : Bool) (hi : i < 35) (hj : j < 35) :
    Means (readH F) (duo n b i j) (2 * stripe n b F (atPoint i) (atPoint j)) := by
  let x : ℤ := 1+2*(n:ℤ)+↑(i/7)+↑(j/7)
  have hx : x.natAbs = horiz n i j := by unfold x horiz; omega
  have hm : x.natAbs < 26 := by rw [hx,horiz]; omega
  have hd : ((i%7:ℕ)-(j%7:ℕ):ℤ).natAbs = distY i j := by unfold distY; omega
  have hs : ((i%7:ℕ)+(j%7:ℕ):ℤ).natAbs = sumY i j := by unfold sumY; omega
  have h₁ := means_mono (q:=readH F) (address (horiz n i j) (distY i j)) 1
  have h₂ := means_mono (q:=readH F) (address (horiz n i j) (sumY i j)) (if b then -1 else 1)
  refine Eq.mp (congrArg (Means _ _) ?_) (h₁.add h₂)
  rw [← hx,← hd,← hs,read_abs hf _ _ hm,read_abs hf _ _ hm]
  cases b <;> simp only [stripe,phase,atPoint,x,↓reduceIte,Bool.false_eq_true,
    Int.cast_neg,Int.cast_one] <;> ring

end XY.Square.Bands.Rays
