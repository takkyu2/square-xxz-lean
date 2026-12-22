module

public import XXZ.ColorLibrary

/-!
# Reusing a checked list of Pauli expansions at different coupling constants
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

def digits : ℕ → ℕ → Terms
  | 0,_ => []
  | n+1,v => (Nat.land v 1048575, bif v.testBit 20 then -1 else 1)::
    digits n (Nat.shiftRight v 21)

def itemsOf (v : ℕ) := digits (Nat.land v 1023) (Nat.shiftRight v 10)

structure Handbook where
  size : ℕ
  label : Index
  entries : Index

def Handbook.list (B : Handbook) (i : ℕ) := itemsOf (B.entries i)

def Prints (D : Index) (l : Terms) (f : World → ℝ) :=
  ∀ᶠ w in large, ∀ d, suma l (mon D w d) = f w

def CheckedRows (D : Index) (B : Handbook) (f : ℕ → World → ℝ) :=
  ∀ i < B.size, Prints D (B.list i) (f (B.label i))

def confirms (a : Page) (l : Terms) := a.ok && a.items == l

theorem confirms_ok {z : Page} {l : Terms} {f}
    (h : Valid D z (fun w _ => f w)) (he : confirms z l) : Prints D l f := by
  simp only [confirms,Bool.and_eq_true,beq_iff_eq] at he
  rw [← he.2]
  exact h he.1

def examinePair (τ : Tickets D) (B : Handbook) (f g : Index) (i : ℕ) :=
  confirms (readPair τ f (g i) (B.label i)) (B.list i)

theorem pairs_checked {τ : Tickets D} {B f g}
    (h : Verified (examinePair τ B f g) 0 B.size) :
    CheckedRows D B (fun k w => moment w (unpack k)) := by
  intro i hi
  exact confirms_ok (readPair_ok τ f (g i) _) (h i (Nat.zero_le i) (by omega))

def fetch (B : Handbook) (i k : ℕ) : Page :=
  ⟨Nat.blt i B.size && Nat.beq k (B.label i), B.list i⟩

theorem CheckedRows.fetch_ok {B : Handbook} {f} (h : CheckedRows D B f) (i k) :
    Valid D (fetch B i k) (fun w _ => f k w) := by
  intro he
  simp only [fetch,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at he
  rw [he.2]
  exact h _ he.1

def atEdges (τ : Tickets D) (f : Index) (B : Tile) : List Edge → ℕ → Page
  | [],_ => none
  | e::l,i => join (readZZ τ f i B e) (atEdges τ f B l (Nat.add i (length B)))

theorem atEdges_ok (τ : Tickets D) (f B l i) :
    Valid D (atEdges τ f B l i) (fun w _ => Dots.total l (zTest w B)) := by
  induction l generalizing i with
  | nil => exact Valid.none _
  | cons e l ih => exact (readZZ_ok τ f i B e).join (ih _)

def readEdges : ℕ → ℕ → List Edge
  | 0,_ => []
  | n+1,v => (pixel (Nat.land v 1023), v.testBit 10)::readEdges n (Nat.shiftRight v 11)

def edgesOf (k : ℕ) := readEdges (Nat.land k 31) (Nat.shiftRight k 5)
def zColumn (k : ℕ) := tile (Nat.land k 1152921504606846975)
def zEdges (k : ℕ) := edgesOf (Nat.shiftRight k 60)
def zNumber (k : ℕ) (w : World) := Dots.total (zEdges k) (zTest w (zColumn k))

def examineZ (τ : Tickets D) (B : Handbook) (f g : Index) (i : ℕ) :=
  confirms (atEdges τ f (zColumn (B.label i)) (zEdges (B.label i)) (g i)) (B.list i)

theorem z_checked {τ : Tickets D} {B f g}
    (h : Verified (examineZ τ B f g) 0 B.size) :
    CheckedRows D B zNumber := by
  intro i hi
  exact confirms_ok (atEdges_ok τ f _ _ (g i)) (h i (Nat.zero_le i) (by omega))

end XY.Square.Dots.Prism
