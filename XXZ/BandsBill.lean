module

public import XXZ.BandsCharge
public import XXZ.BandsTable
public import XXZ.BandsCredit

/-!
# Uniform convergence for all four price coefficients on a fixed tile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def oddRow (M : Moments) (n : ℕ) : Ticket where
  toFun h := ∑ z ∈ disc n, h z * M n z
  map_add' f g := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

def Rates.net (p : Rates) (h : Harmonics) (d : ℝ) : Bill :=
  fun M r => p.first * oddRow M 1 h + p.third * oddRow M 3 h +
    p.fifth * oddRow M 5 h + p.inv * d * r

def Rates.bill (p : Rates) (c : Cubic) (M : Moments) (r : ℝ) : Ticket :=
  p.first • oddRow M 1 + p.third • oddRow M 3 + p.fifth • oddRow M 5 + (p.inv*r) • c.charge

theorem Rates.collect (p : Rates) (c : Cubic) (M : Moments) (r : ℝ) (h : Harmonics) :
    p.bill c M r h = p.net h (c.charge h) M r := by
  simp only [bill,net,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem Rates.price_le (p : Rates) (c : Cubic) (hi : 0 ≤ p.inv) (hr : 0 ≤ r)
    (hc : 1/(8*(1-dispersion x y)) ≤ c.atGap (1-dispersion x y)) (M : Moments) :
    p.price M r x y ≤ p.bill c M r (notes x y) := by
  rw [Rates.collect,Rates.net,Cubic.price,Rates.price]
  change _ ≤ p.first * expand M 1 x y + p.third * expand M 3 x y + p.fifth * expand M 5 x y + _
  rw [div_eq_mul_inv] at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hi hr)]

theorem row_limit {f : ℕ → Harmonics} {h : Harmonics} (hf : Tendsto f atTop (𝓝 h))
    (a : ℝ) (n : ℕ) :
    Under (fun i M _ => a * oddRow M n (f i)) (fun M _ => a * oddRow M n h) := by
  have he (g : Harmonics) (M : Moments) : a * oddRow M n g =
      ∑ z ∈ disc n, (a*g z)*M n z := by
    simp only [oddRow,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,mul_assoc]
  simp only [he]
  apply Under.sum (f:=fun z i M _ => a * f i z * M n z) (q:=fun z M _ => a * h z * M n z)
  intro z _
  exact Under.coeff (C:=cost n*cost 0) (Q:=fun M _ => M n z)
    (((tendsto_pi_nhds.mp hf) z).const_mul a) (fun M _ hm _ => hm z n 0)

theorem bill_limit (m I J : ℕ) (j : Pin) (p : Rates) (c : Cubic) :
    Under (fun n M r => p.bill c M r (recap m I J j n))
      (p.net (table m I J j) (c.charge (table m I J j))) := by
  have ht := recap_limit m I J j
  have hu := ((c.continuous.tendsto _).comp ht).const_mul p.inv
  simp only [Rates.collect,Rates.net]
  exact (((row_limit ht p.first 1).add (row_limit ht p.third 3)).add
    (row_limit ht p.fifth 5)).add (Under.coeff (C:=3) (Q:=fun _ r => r) hu
      (fun _ r _ hr => by rw [abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)]; exact hr.2))

end XY.Square.Bands
