module

public import XXZ.BandsCharge
public import XXZ.BandsTable

/-!
# Pulling an arbitrary harmonic linear form through a finite grid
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

theorem recap_sum (m I J : ℕ) (p : Pin) (n : ℕ) (T : Ticket) :
    T (recap m I J p n) = 25 * sample n (fun x y =>
      weight p x y * T (notes (stretch m I x) (stretch m J y))) := by
  let g (c d : Bool) (i j : ℕ) :=
    weight p (point n c i) (point n d j) •
      notes (stretch m I (point n c i)) (stretch m J (point n d j))
  have he : recap m I J p n = (25/(4*(n:ℝ)^2)) •
      ∑ c, ∑ d, ∑ i ∈ range n, ∑ j ∈ range n, g c d i j := by
    funext z
    simp only [recap,sample_sum,area,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,g,notes]
    ring
  rw [he,sample_sum]
  simp only [area,map_smul,map_sum,smul_eq_mul,g]
  ring

theorem sample_group {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ → ℝ) (n : ℕ) :
    sample n (fun x y => ∑ i, f i x y) = ∑ i, sample n (f i) := by
  rw [← map_sum]
  congr 1
  funext x y
  simp only [Finset.sum_apply]

end XY.Square.Bands
