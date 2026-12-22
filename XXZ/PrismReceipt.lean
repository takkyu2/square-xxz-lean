module

public import XXZ.PrismCorrection

/-!
# Positive and stationary summands away from isotropy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Atlas

variable {D : Index} {a b : Pages} {p q : List Equation}

def Liable (D : Index) (n : ℕ) (a : Pages) (p : List Equation) :=
  ∀ᶠ w in large, ∃ x : ℝ, Amount D n a w x ∧ (1-ratio w) * correction p w ≤ x

theorem no_cost (h : Profits D n a) : Liable D n a [] := by
  simpa [Liable,correction,Profits] using h

theorem on_account {B s l} (h : testStation D n B p s l) : Liable D n (spread l) p := by
  filter_upwards [relocate (E:=none) (station_lines B (D ∘ l.labels) s p) h,
    correction_eq p] with w hw he
  exact ⟨_,hw,he.symm.le⟩

theorem Liable.add (h : Liable D n a p) (g : Liable D n b q) :
    Liable D n (join a b) (p++q) := by
  filter_upwards [h,g] with w hw gw
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨y,hy,hy'⟩ := gw
  refine ⟨_,hx.add hy,?_⟩
  rw [correction,total_append,mul_add]
  exact add_le_add hx' hy'

theorem Liable.earns (h : Liable D n a p) : Earns D n a := by
  filter_upwards [h] with w hw hi
  obtain ⟨x,hx,hx'⟩ := hw
  rw [ratio,show w.K = 2*w.t from hi,div_self (by have := w.ht; positivity),sub_self,zero_mul] at hx'
  exact ⟨_,hx,hx'⟩

theorem receipt {t c e : ℤ} {r f} {x : World → ℝ}
    (hn : 0 < n) (h0 : D 0 = 0) (h1 : unpack (D 1) = [(0,step true)])
    (ha : Gives D n a x) (hb : Liable D n b p)
    (hr : Verified (rates D r f) 0 n) (hc : Verified (closed ∘ balance t a b c e r) 0 n) :
    ∀ᶠ w in large, (c:ℝ)+4*e*target w-sumNat f n +
      3*(1-ratio w)*correction p w ≤ (t:ℝ)*x w := by
  filter_upwards [ha,hb] with w hw h'
  obtain ⟨y,hy,hy'⟩ := h'
  obtain ⟨z,hz,hz'⟩ := bill_ok hr w
  have hu := ((((hw.mul t).add (hy.mul (-3))).add (front_ok c e hn h0 h1 w)).add hz).done hc
  push_cast at hu
  linarith only [hu,hy',hz']

theorem deduct (p) (w : World) :
    -3*|ratio w-1| * Dots.total p price ≤ 3*(1-ratio w)*correction p w := by
  have hb := neg_le_of_abs_le ((abs_mul (1-ratio w) (correction p w)).le.trans
    (mul_le_mul_of_nonneg_left (correction_abs w p) (abs_nonneg _)))
  rw [abs_sub_comm] at hb
  linarith only [hb]

end XY.Square.Dots.Prism
