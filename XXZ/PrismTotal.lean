module

public import XXZ.PrismLinear

/-!
# One checked polynomial for the full change of the moment functional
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

def totalChange (l : List Item) (z : ℤ) (f : ℕ → ℤ) : Terms :=
  l.flatMap fun x => prod (amount x f) (adjust x z)

theorem Library.delta {l : List Item} (h : Library D l) (z f) :
    ∀ᶠ w in large, ∀ d, suma (totalChange l z f) (mon D w d) =
      3000*4^6 * values l f (diff w d z) := by
  filter_upwards [all_in (fun x hx => diff_eq x (h x hx) z f)] with w hw d
  rw [suma,totalChange,total_flat,values,← total_mul]
  exact total_eq fun x hx => hw x hx d

def scaleNet : ℤ := 3000*4^6*2^80

theorem Library.change {l : List Item} {f} (h : Library D l) (hc : checks C T r s l f)
    (z : ℤ) :
    ∀ᶠ w in large, ∀ d, suma (totalChange l z f) (mon D w d) =
      (scaleNet:ℝ)*(net C T r s (channel w d (mix z)) - net C T r s (Spins.profile w)) := by
  filter_upwards [h.delta z f] with w hw d
  have he : values l f (diff w d z) =
      values l f (channel w d (mix z)) - values l f (channel w 1 (1/3)) := by
    simp only [values,diff,sub_eq_add_neg,mul_add,mul_neg,total_add]
    have hn (u : List Item) (q : Item → ℝ) :
        Dots.total u (fun x => -q x) = -Dots.total u q := by
      induction u with
      | nil => simp
      | cons x l ih => rw [total_cons,total_cons,ih,neg_add]
    rw [hn]
  rw [hw,he,h.aligned hc (sym w d (mix z)),h.aligned hc (sym w 1 (1/3)),trial,scaleNet]
  push_cast
  ring

end XY.Square.Dots.Prism
