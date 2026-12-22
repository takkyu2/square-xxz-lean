module

public import XXZ.BandsRegister

/-!
# An independently verifiable pair of integers for each tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Ledger

open Finset Factor SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {n m I J i j k : ℕ} {u v a b : ℝ}

abbrev Note := ℤ × ℤ

def subtotal (n I J x y z t : ℕ) : Note :=
  let r := contribute x y z t
  (r,costUp (invoice n I J) (mirror (unroll r) 0) (totalInv z t))

def Recorded (P : Program) (n I J : ℕ) (v : Note) :=
  ∃ T : Chart, Size T (2^417) ∧ v.1 = foldPrice T ∧ Parcel P (2^n) I J (portfolio T v.2)

set_option exponentiation.threshold 512 in
theorem mirrored_cost {T : Chart} {z : ℤ} (ht : Size T (2^417)) (he : z = foldPrice T)
    (q : PolynomialPrice) (s : ℤ) :
    costUp q (mirror (unroll z) 0) s = costUp q (mirror T 0) s := by
  have h (i j : ℕ) (hi : i < 6) (hj : j < 6) : mirror (unroll z) 0 i j = mirror T 0 i j := by
    have hh := ht.relax (by decide : (2:ℤ)^417 ≤ 2^471)
    unfold mirror
    rw [recover hh he (by decide) hi hj,recover hh he (by decide) hj hi]
  simp only [costUp,invoiceTotal,polyCost,h 0 0 (by decide) (by decide),
    h 1 0 (by decide) (by decide),h 2 0 (by decide) (by decide),h 1 1 (by decide) (by decide),
    h 3 0 (by decide) (by decide),h 2 1 (by decide) (by decide)]

theorem note_of_tile {C : Chart} {E : Rows} {x y z t : ℕ}
    (hi : Within n I) (hj : Within n J) (hp : 0 < max I J)
    (hl : 0 < bottom n I J) (ht : 0 < topGap n I J)
    (cx : Cached n I x) (cy : Cached n J y) (he : Funded C n E)
    (hh : Respects C n I J E z t)
    (hv : ∀ p, verified (tokens z t p)) :
    Recorded (program C) n I J (subtotal n I J x y z t) := by
  have hw := size_totals hi hj (tokens z t)
  have hx := contrib_eq cx cy z t
  refine ⟨_,hw,hx,?_⟩
  have h₁ : Admissible (program C) (2^n) I J (fun p => amounts (data (tokens z t p))) :=
    ⟨_,table_screen hi hj he hh,fun p => verified_sound (hv p)⟩
  simp only [subtotal,mirrored_cost hw hx,total_inv_eq]
  exact parcel_bound hi hj hp h₁ hl ht

end XY.Square.Bands.Ledger
