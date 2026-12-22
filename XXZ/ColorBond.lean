module

public import XXZ.ColorSlice
public import XXZ.ColorShift
public import XXZ.ColorReturn

/-!
# Converting the spatial matching proof into a directional inequality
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

def postTerms (x : ℕ) (e : ℤ) (u v : Terms) : Terms :=
  bend (prod 27 u ++ firstTerm x e) ++ prod (-1) v

def Owed (D : Index) (A : Test) (c e : ℤ) (k : ℕ) (l : Terms) :=
  ∀ᶠ w in large, (c:ℝ) + 4*e*pressureTest w + suma l (mon D w (ratio w)) -
    27*|ratio w-1| * k ≤ (marketScale:ℝ)*A.invariant w

variable {p : List Equation} {f : World → ℝ}

theorem posted (ha : ∀ᶠ w in large, (c:ℝ) + 4*e*target w +
    27*(1-ratio w)*correction p w - f w ≤ (marketScale:ℝ)*A.invariant w)
    (hx : first D n) (hm : ∀ᶠ w in large, ∀ d, suma r (mon D w d) = f w)
    (hz : ∀ᶠ w in large, ∀ d, |correction p w - suma z (mon D w d)| ≤ k) :
    Owed D A c e k (postTerms n e z r) := by
  filter_upwards [ha,hm,hz] with w hw h' he
  have hh := neg_le_of_abs_le ((abs_mul (1-ratio w)
      (correction p w-suma z (mon D w (ratio w)))).le.trans
    (mul_le_mul_of_nonneg_left (he (ratio w)) (abs_nonneg _)))
  rw [abs_sub_comm] at hh
  rw [postTerms,plus_sum,bend_sum,plus_sum,prod_sum,firstTerm_ok hx,prod_sum,h',pressureTest]
  push_cast
  linarith only [hw,hh]

theorem post_all {b t : Handbook} {s : Atlas.Slice} {g} (hx : first D n)
    (h : Promised E m A s p c e)
    (hb : Matches D b) (ht : CheckedRows D t zNumber)
    (hs : (matchGroup b E s m).ok) (hg : (zGroup t g p 0).ok) :
    Owed D A c e (zFee t g p 0)
      (postTerms n e (zGroup t g p 0).items (matchGroup b E s m).items) :=
  posted h hx (matchGroup_ok hb E s m hs) (zGroup_ok ht g p 0 hg)

end XY.Square.Dots.Prism
