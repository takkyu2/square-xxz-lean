module

public import XXZ.PrismLibrary

/-!
# Subtraction of the isotropic reference at the operator level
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

def prod (x : ℤ) (l : Terms) : Terms := l.map fun b => (b.1,Int.mul x b.2)

def flatten (l : Terms) : Terms := l.map fun b => (idx 0 (idOf b.1),b.2)

theorem plus_sum (f) (l r : Terms) : suma (l++r) f = suma l f + suma r f :=
  total_append ..

theorem prod_sum (f) (x : ℤ) (l : Terms) :
    suma (prod x l) f = (x:ℝ) * suma l f := by
  rw [suma,suma,prod,total_map,← total_mul]
  apply total_eq
  intro a _
  change ((x*a.2:ℤ):ℝ)*f a.1 = _
  rw [Int.cast_mul,mul_assoc]

theorem flatten_sum (D w d l) : suma (flatten l) (mon D w d) = suma l (mon D w 1) := by
  rw [suma,suma,flatten,total_map]
  apply total_eq
  intro a _
  change (a.2:ℝ)*mon D w d (idx 0 (idOf a.1)) = _
  rw [at_idx,pow_zero,one_mul,mon,one_pow,one_mul]

def adjust (x : Item) (z : ℤ) :=
  (prod (3000-z) x.plane ++ prod z x.axis) ++
  (prod (-2000) (flatten x.plane) ++ prod (-1000) (flatten x.axis))

def mix (z : ℤ) := (z:ℝ)/3000

theorem adjust_eq (x : Item) (h : x.sound D) (z : ℤ) :
    ∀ᶠ w in large, ∀ d, suma (adjust x z) (mon D w d) =
      3000 * 2^x.n * (
        ((1-mix z) * sample w d (x.i,x.j) (x.n/2) ((x.n+1)/2) .x +
          mix z * sample w d (x.i,x.j) (x.n/2) ((x.n+1)/2) .z) -
        ((1-1/3) * sample w 1 (x.i,x.j) (x.n/2) ((x.n+1)/2) .x +
          (1/3) * sample w 1 (x.i,x.j) (x.n/2) ((x.n+1)/2) .z)) := by
  filter_upwards [h.2.2.2.1,h.2.2.2.2.1] with w hx hz d
  simp only [adjust,plus_sum,prod_sum,flatten_sum,hx,hz,mix]
  rw [show dye true = .z from rfl,show dye false = .x from rfl]
  push_cast
  ring

def diff (w : World) (d : ℝ) (z : ℤ) : Moments :=
  fun n p => channel w d (mix z) n p - channel w 1 (1/3) n p

def amount (x : Item) (f : ℕ → ℤ) :=
  f x.index * alt (x.i,x.j) * (4:ℤ)^(5-x.n)

theorem diff_eq (x : Item) (h : x.sound D) (z : ℤ) (f) :
    ∀ᶠ w in large, ∀ d, suma (prod (amount x f) (adjust x z)) (mon D w d) =
      3000*4^6 * ((f x.index:ℝ)*diff w d z x.n (x.i,x.j)) := by
  filter_upwards [adjust_eq x h z] with w he d
  have hr : rep (x.i,x.j) = ((x.i:ℤ),(x.j:ℤ)) := by
    simpa [rep] using h.2.1
  have hs : (4:ℝ)^6 = 4*4^(5-x.n)*2^x.n*2^x.n := by
    rw [mul_assoc _ (2^x.n),← mul_pow,show (2:ℝ)*2=4 by norm_num,
      mul_assoc,← pow_add,Nat.sub_add_cancel h.1]; norm_num
  rw [prod_sum,he,amount,diff,channel,channel,hr,hs]
  push_cast
  rw [alt_stagger]
  field_simp

end XY.Square.Dots.Prism
