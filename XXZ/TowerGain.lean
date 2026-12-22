module

public import XXZ.TowerGrowth

/-!
# A numerical-radius trial without selecting charge sectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

theorem br_re (w : Wave X) (hv : mass v = 1) : (br w v).re ≤ √(mass w) := by
  apply (Complex.re_le_norm _).trans
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq (by rw [← mass,← mass,hv,Real.sqrt_one,mul_one])

theorem gain (ha : Positive A) (hc : 0 ≤ c) (hv : 0 ≤ v) (hu : mass v = 1) (n : ℕ) :
    let w := geom A c n *ᵥ v
    mass w - √(mass w) ≤ c*(ev w A).re := by
  let w := geom A c n *ᵥ v
  have hh := inner_mono (geom_pos ha hc hv n) (sub_nonneg.mpr (geom_inc ha hc hv n))
  rw [geom_succ A v c n,br_sub,br_self,br_add,br_smul,br_ev,
    Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.re_ofReal_mul] at hh
  change mass w - √(mass w) ≤ c*(ev w A).re
  change 0 ≤ (br w v).re + c*(ev w A).re - mass w at hh
  linarith only [hh,br_re w hu]

theorem scaled_growth (ha : Positive A) (hd : ‖adOp Aᴴ A‖ ≤ δ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hv : 0 ≤ v) (hu : mass v = 1)
    (hx : r+n*δ ≤ mass (A *ᵥ v)) :
    (c^2*r)^n ≤ mass (geom A c n *ᵥ v) := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (chain hd hr hu hx).1
    (by positivity)).trans (growth ha hc hv n)

end XY.Square.Tower
