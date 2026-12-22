module

public import XXZ.PrismTotal

/-!
# A frequency estimate with separate invariant and directional coordinates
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

structure Test where
  weights : Chart
  prices : Chart
  result : Ledger.Note
  x : ℤ
  y : ℤ
  z : ℤ
  tariff : ℕ → ℤ

namespace Test
variable (A : Test)

def atom := strength (program A.weights)
def chart := Ledger.unroll A.result.1
def cost (d : ℝ) := chargeAt A.result (1-mix A.z + mix A.z / d)

def Accepted (l : List Item) :=
  Quiet A.prices ∧ Rays.Backs A.weights A.prices ∧ 0 < A.atom ∧
    Bands.Pays Bank (program A.weights) (finalBill A.result) ∧
    mix A.z ∈ Set.Icc (0:ℝ) 1 ∧ checks A.prices A.chart A.x A.y l A.tariff

def invariant (w : World) := net A.prices A.chart A.x A.y (profile w)
def directed (l : List Item) := totalChange l A.z A.tariff

def returnAt (D : Index) (l : List Item) (w : World) :=
  A.invariant w + suma (A.directed l) (mon D w (ratio w)) / (scaleNet:ℝ) - A.cost (ratio w)

variable {l : List Item}

theorem ready (h : Library D l) (ht : A.Accepted l)
    {q : Bool} {hk : 0 < K} (hl : 1/3 ≤ K) (hu : K ≤ 2)
    (hq : mainAxis q (1/2) K) : Claim hk q A.atom (A.returnAt D l) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ht
  have he := quote (hK:=hk) hl hu h5 hq h1 h2 h3 h4 (fraction A.x) (fraction A.y)
  apply he.replace
  filter_upwards [h.change h6 A.z] with w hw _ _
  have hn : (scaleNet:ℝ) ≠ 0 := by norm_num [scaleNet]
  rw [returnAt,directed,hw,mul_div_cancel_left₀ _ hn,invariant,add_sub_cancel]
  exact le_rfl

end Test

end XY.Square.Dots.Prism
