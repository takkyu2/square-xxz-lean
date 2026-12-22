module

public import XXZ.PrismShift

/-!
# Translation of whole monomial columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def relocate (r k : ℕ) := unitKey (degree k) (slideBits r (both k))

def moved (r : ℕ) (l : Spins.Terms) := l.map fun a => (relocate r a.1,a.2)

def ready (s : List ℕ) (r : ℕ) (l : Spins.Terms) :=
  l.all fun a => holds s (both a.1) && enclosed r (both a.1)

theorem moved_eq {s : List ℕ} {r : ℕ} {z : Cell} {l : Spins.Terms}
    (hs : soundShift s r z) (hl : ready s r l) (w t d) :
    rowOp w (locate t) d (moved r l) = rowOp w (locate (t+z)) d l := by
  simp only [ready,List.all_eq_true,Bool.and_eq_true,enclosed_iff] at hl
  rw [rowOp,rowOp,moved,lin,lin,total_map]
  apply total_eq
  intro a ha
  simp only [relocate]
  rw [elem_value w (locate t) d (degree a.1) (hl a ha).2,
      slide_string hs (hl a ha).1 (hl a ha).2 w t,elem]

def home := locate (6,6)

theorem moved_wave {s : List ℕ} {r : ℕ} {z : Cell} {l : Spins.Terms} {a : Bool}
    (h : Column 330 a n l) (hs : soundShift s r z) (hl : ready s r l) :
    ∀ᶠ w in large, ∀ d, (2:ℂ)^n • wave w d z (dye a) n =
      Complex.I • rowOp w home d (moved r l) := by
  filter_upwards [h ((6,6)+z)] with w hw d
  have hx : (6,6) + z + pixel 330 = z := by
    rw [add_comm _ z,add_assoc,show (6,6) + pixel 330 = (0:Cell) by decide,add_zero]
  rw [home,moved_eq hs hl,← hw,hx]

theorem centered {l : Spins.Terms} {a : Bool} (h : Column 330 a n l) :
    ∀ᶠ w in large, ∀ d, (2:ℂ)^n • wave w d 0 (dye a) n =
      Complex.I • rowOp w home d l := by
  simpa only [home,show (6,6) + pixel 330 = (0:Cell) by decide] using h (6,6)

end XY.Square.Dots.Prism
