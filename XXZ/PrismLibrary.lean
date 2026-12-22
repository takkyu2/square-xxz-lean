module

public import XXZ.PrismOffer

/-!
# Summing the reduced moments with an arbitrary list of integer prices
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

structure Item where
  index : ℕ
  n : ℕ
  i : ℕ
  j : ℕ
  plane : Terms
  axis : Terms

def Item.sound (D : Index) (x : Item) :=
  x.n ≤ 5 ∧ x.j ≤ x.i ∧ x.i < 32 ∧
    Expanded D false x.n (x.i,x.j) x.plane ∧ Expanded D true x.n (x.i,x.j) x.axis ∧
    MBound x.plane ∧ MBound x.axis

def Library (D : Index) (l : List Item) := ∀ x ∈ l, x.sound D

theorem Library.nil (D : Index) : Library D [] := by simp [Library]

theorem Library.cons {l : List Item} {x : Item} (h : x.sound D)
    (t : Library D l) : Library D (x::l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hh
  · exact h
  exact t _ hh

theorem Library.append {l l' : List Item} (h : Library D l)
    (k : Library D l') : Library D (l++l') :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

def values (l : List Item) (f : ℕ → ℤ) (M : Moments) :=
  Dots.total l fun x => (f x.index:ℝ) * M x.n (x.i,x.j)

def charge (l : List Item) (f : ℕ → ℤ) :=
  Spins.collect (fun x => monomial (key x.n x.i x.j) (f x.index)) l

theorem Library.means {l : List Item} (h : Library D l) (f M) :
    Means (slotVal M) (charge l f) (values l f M) := by
  apply sum_ok
  intro x hx
  have hh := h x hx
  have he := means_mono (q:=slotVal M) (key x.n x.i x.j) (f x.index)
  rw [key_val M _ hh.2.2.1 (hh.2.1.trans_lt hh.2.2.1)] at he
  exact he

def checks (C T : Chart) (r s : ℤ) (l : List Item) (f : ℕ → ℤ) :=
  closed (sumR (offer C T r s) (mulR (-1) (charge l f)))

theorem Library.aligned {l : List Item} {f}
    (h : Library D l) (hc : checks C T r s l f) (hm : symmetric M) :
    values l f M = 2^80 * net C T r s M := by
  have he := ((offer_ok hm C T r s).add ((h.means f M).mul (-1))).done hc
  norm_num at he
  linarith only [he]

end XY.Square.Dots.Prism
