module

public import XXZ.BandsPacked
public import XXZ.BandsSettle

/-!
# The degree-fourteen numerator of the four-pole spectral inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Factor

open Finset SquareBand SquareBand.Gram SquareBand.Strip.Lanes

variable {w m n k : ℕ} {a b x y : ℤ} {u v t r s : ℝ}

def numer {R : Type} [CommRing R] (f : ℕ → R) (x : R) : R :=
  let v := x*x
  let a := (961:R)+10000*v
  let b := (361:R)+625*v
  let c := (961:R)+400*v
  let d := (3249:R)+400*v
  let q := f 0 - f 4*x + f 1*v - f 5*x*v + f 2*v*v - f 6*x*v*v + f 3*v*v*v
  q*(a*b*c*d) - v*(f 7*10000*(b*c*d) + f 8*625*(a*c*d) + f 9*400*(a*b*d) + f 10*400*(a*b*c))

abbrev Data := ℕ → ℤ
def present (f : Data) (i : ℕ) := (f i:ℝ)
def bounded (f : Data) := ∀ i, (f i).natAbs ≤ 2^88

theorem rep_numer {f : Data} (hf : bounded f) (w : ℕ) (u : ℝ) :
    Rep w u (numer f (2^w)) (numer (present f) u) (2^146) := by
  have h (j : ℕ) := (Rep.value w u (f j)).relax (hf j)
  have x := Rep.var w u
  have v := x.mul x
  have ha := (Rep.nat w u 961).add ((Rep.nat w u 10000).mul v)
  have hb := (Rep.nat w u 361).add ((Rep.nat w u 625).mul v)
  have hc := (Rep.nat w u 961).add ((Rep.nat w u 400).mul v)
  have hd := (Rep.nat w u 3249).add ((Rep.nat w u 400).mul v)
  have q := ((((((h 0).sub ((h 4).mul x)).add ((h 1).mul v)).sub
    (((h 5).mul x).mul v)).add (((h 2).mul v).mul v)).sub
      ((((h 6).mul x).mul v).mul v)).add ((((h 3).mul v).mul v).mul v)
  have e₁ := ((h 7).mul (Rep.nat w u 10000)).mul ((hb.mul hc).mul hd)
  have e₂ := ((h 8).mul (Rep.nat w u 625)).mul ((ha.mul hc).mul hd)
  have e₃ := ((h 9).mul (Rep.nat w u 400)).mul ((ha.mul hb).mul hd)
  have e₄ := ((h 10).mul (Rep.nat w u 400)).mul ((ha.mul hb).mul hc)
  have H := (q.mul (((ha.mul hb).mul hc).mul hd)).sub (v.mul (((e₁.add e₂).add e₃).add e₄))
  simp only [Nat.cast_ofNat] at H
  exact H.relax (by decide)

def proofValue (f : Data) (a b : ℕ) :=
  let x := factor a
  let y := factor b
  numer f (2^208) * 2^48 - (x*x + (2:ℤ)^208 * (y*y))

def check (f : Data) (a b : ℕ) : Bool := noBorrow 202 208 16 (proofValue f a b)

theorem check_sound {f : Data} (hf : bounded f) {a b : ℕ}
    (hc : check f a b) (hu : 0 ≤ u) : 0 ≤ numer (present f) u := by
  obtain ⟨x,hx⟩ := rep_factor a u
  obtain ⟨y,hy⟩ := rep_factor b u
  have H := ((rep_numer hf 208 u).mul ((Rep.nat 208 u 2).pow 48)).sub
    ((hx.mul hx).add ((Rep.var 208 u).mul (hy.mul hy)))
  simp only [Nat.cast_ofNat] at H
  have hp := H.positive (d:=202) (n:=16) hu (by decide) (by decide) (by decide) hc
  exact nonneg_of_mul_nonneg_left
    ((add_nonneg (mul_self_nonneg x) (mul_nonneg hu (mul_self_nonneg y))).trans
      (sub_nonneg.mp hp)) (by norm_num)

end XY.Square.Bands.Factor
