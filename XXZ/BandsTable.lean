module

public import XXZ.BandsSample

/-!
# Limits of individual normalized harmonic tests on a tile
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

def line (m I : ℕ) (i : Tap) (k : ℤ) :=
  5 * integral01 (fun x => quart i x * harm k (stretch m I x))

def weave (f g : ℤ → ℝ) (z : Cell) := (f z.1*g z.2 + f z.2*g z.1)/2

def table (m I J : ℕ) (p : Pin) := weave (line m I p.1) (line m J p.2)

def recap (m I J : ℕ) (p : Pin) (n : ℕ) (z : Cell) :=
  25 * sample n (fun x y => weight p x y * basis z (stretch m I x) (stretch m J y))

theorem recap_limit (m I J : ℕ) (p : Pin) :
    Tendsto (recap m I J p) atTop (𝓝 (table m I J p)) := by
  rw [tendsto_pi_nhds]
  intro z
  let h (i : Tap) (I : ℕ) (k : ℤ) := fun x => quart i x * harm k (stretch m I x)
  have hc i I k : Continuous (h i I k) := by unfold h quart harm stretch; fun_prop
  let t (a b : ℤ) := fun x y => h p.1 I a x * h p.2 J b y
  have ht a b := sample_tensor_limit (hc p.1 I a) (hc p.2 J b)
  have he : (fun x y => weight p x y * basis z (stretch m I x) (stretch m J y)) =
      (1/2:ℝ) • (t z.1 z.2 + t z.2 z.1) := by
    funext x y
    simp only [t,h,weight,basis,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have ht' := ((ht z.1 z.2).add (ht z.2 z.1)).const_mul (1/2:ℝ)
  simp only [recap,he,map_smul,map_add,smul_eq_mul]
  convert ht'.const_mul (25:ℝ) using 2
  unfold table weave line h
  ring

end XY.Square.Bands
