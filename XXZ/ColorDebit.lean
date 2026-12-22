module

public import XXZ.ColorBond

/-!
# Using one common integer denominator for every direction and degree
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

def amountScale : ℤ := 3375 * 2^98

def priceOf (D : Index) (A : Test) (c e : ℤ) (k : ℕ) (l : Terms) (w : World) :=
  (1000*((c:ℝ)+4*e*pressureTest w) + suma l (mon D w (ratio w)) -
    27000*|ratio w-1| * k) / (amountScale:ℝ) - A.cost (ratio w)

def Proceeds (D : Index) (A : Test) (q : Bool) (c e : ℤ) (k : ℕ) (l : Terms) :=
  ∀ {K : ℝ} (hk : 0 < K), 1/3 ≤ K → K ≤ 2 → mainAxis q (1/2) K →
    Claim hk q A.atom (priceOf D A c e k l)

def discount (q : Bool) (cs : List Comparison) (g b : Terms) :=
  prod (-3375) g ++ (prod (-3375 * 2^50) b ++ prod (-3375 * 2^52) (chargesAt q cs))

def Allowance (D : Index) (q : Bool) (r : Terms) :=
  ∀ᶠ w in large, mainAxis q w.t w.K → suma r (mon D w (ratio w)) ≤ 0

theorem allow {cs : List Comparison} {g : ℕ → ℤ} (hc : cs.all fun c => c.obeys D)
    (hg : SpinForm.Nonnegative D m g) (hb : Cancels D z) (q : Bool) :
    Allowance D q (discount q cs (SpinForm.account g m) z) := by
  filter_upwards [hg,hb] with w hw he hq
  have h := chargesAt_ok hc hq (ratio w)
  rw [discount,plus_sum,plus_sum,prod_sum,prod_sum,prod_sum,he]
  push_cast
  linarith only [h,hw]

def debited (j : List Item) (A : Test) (l r : Terms) :=
  prod 72 (A.directed j) ++ (prod 1000 l ++ r)

theorem Owed.quote {j : List Item} (h : Owed D A c e k l) (ha : Allowance D q r)
    (ht : A.Accepted j) (hj : Library D j) :
    Proceeds D A q c e k (debited j A l r) := by
  intro K hk hl hu hq
  apply (A.ready hj ht (hk:=hk) hl hu hq).replace
  filter_upwards [h,ha] with w hw hr ht' hk'
  have hm : mainAxis q w.t w.K := by rwa [ht',hk']
  have he := hr hm
  rw [priceOf,Test.returnAt,debited,plus_sum,plus_sum,prod_sum,prod_sum]
  norm_num [amountScale,scaleNet,marketScale] at hw ⊢
  linarith only [he,hw]

theorem Proceeds.swap (h : Proceeds D A q c e k l)
    (he : ∀ f, suma l f = suma r f) : Proceeds D A q c e k r := by
  intro K hk hl hu hq
  apply (h hk hl hu hq).replace
  filter_upwards with w _ _
  rw [priceOf,priceOf,he]

end XY.Square.Dots.Prism
