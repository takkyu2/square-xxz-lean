module

public import XXZ.PivotTransport

/-!
# Control of the adjacent-charge gain along the scale sequence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem swing {u v w z : Wave X} (ha : ‖A‖ ≤ 1) (hv : len v ≤ 1) (hw : len w ≤ 1)
    (hu : len (u-v) ≤ ε) (hz : len (w-z) ≤ ε) :
    2*(br u (A *ᵥ w)).re ≤ 2*(br v (A *ᵥ z)).re + 4*ε := by
  have h₁ := (len_real (u-v) (A *ᵥ w)).trans
    ((mul_le_of_le_one_right (len_nn _) ((len_contract ha _).trans hw)).trans hu)
  have h₂ := (len_real v (A *ᵥ (w-z))).trans
    ((mul_le_of_le_one_left (len_nn _) hv).trans ((len_contract ha _).trans hz))
  rw [sub_br,Complex.sub_re] at h₁
  rw [mulVec_sub,br_sub,Complex.sub_re] at h₂
  linarith only [h₁,h₂]

theorem small (hv : mass ψ = 1) (k i : ℕ) : len (run ψ k i) ≤ 1 :=
  (len_contract (degree ..) _).trans_eq (len_unit hv)

theorem shift (hk : Big k) (hl : Azimuth.size (k+1) ≤ L) (hd : d ≤ k)
    (hv : mass ψ = 1) (he : len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 3*tail k)
    (hi : i < d) : gain ψ k i ≤ gain ψ (k+1) i + 16*d*tail k := by
  have ht : 0 < tail k := down_pos _
  have hh (j) (hj : j ≤ d) : len (run ψ k j - run ψ (k+1) j) ≤ (d:ℝ)*(4*tail k) :=
    (transport hk hl (hj.trans hd) hv he).trans (by gcongr)
  rw [show 16*(d:ℝ)*tail k = 4*(d*(4*tail k)) by ring]
  exact swing (ladder_op_norm ..) (small hv _ _) (small hv _ _) (hh _ hi) (hh _ hi.le)

def Holds (p : Parameters) (ψ : Wave (Site L)) (k d : ℕ) (ε : ℝ) :=
  ∀ i < d, magnetization p - ε/2 + 32*d*tail k ≤ gain ψ k i

theorem advance (hk : Big k) (hl : Azimuth.size (k+1) ≤ L) (hd : d ≤ k)
    (hv : mass ψ = 1) (he : len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 3*tail k)
    (h : Holds p ψ k d ε) : Holds p ψ (k+1) d ε := by
  intro i hi
  linarith only [h i hi,shift hk hl hd hv he hi,mul_le_mul_of_nonneg_left (tail_fast hk.two)
    (Nat.cast_nonneg (α:=ℝ) d)]

end XY.Square.Pivot
