module

public import XXZ.PivotCost

/-!
# Normalizing the adjacent-number trial without a sector hypothesis on the energy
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

theorem excite (hε : 0 < ε) (he : ε ≤ magnetization p) (he' : magnetization p ≤ d*(ε/2))
    (hc : HasCount N ψ) (hv : mass ψ = 1)
    (hg : ∀ i < d, magnetization p - ε/2 ≤ gain ψ k i)
    (hs : Faint.cost q (bundle ψ k d) ≤ s^2) : Sources.Polarized p q s ε L := by
  obtain ⟨h₁,h₂⟩ := mass_range hc hv k d
  obtain ⟨z,hz⟩ := normalize_wave _ (zero_lt_one.trans_le h₁)
  refine ⟨_,hz,?_,?_⟩
  · rw [mass_smul] at hz
    rw [Faint.cost_scale]
    exact (mul_le_of_le_one_left (Faint.cost_nn ..)
      ((le_mul_of_one_le_right (sq_nonneg ‖z‖) h₁).trans_eq hz)).trans hs
  have hh : (d:ℝ)*(magnetization p - ε/2) ≤ 2*(ev (bundle ψ k d) (ladder 0 false)).re := by
    rw [gain_sum hc]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s:=range d) fun i hi => hg i (mem_range.mp hi))
  have ha : mass (bundle ψ k d) * (magnetization p-ε) ≤
      2*(ev (bundle ψ k d) (ladder 0 false)).re :=
    (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr he)).trans
      (by linarith only [hh,he',hε])
  rw [mass_smul] at hz
  rw [ev_scale,Complex.smul_re,smul_eq_mul,mul_left_comm]
  simpa only [← mul_assoc,hz,one_mul] using mul_le_mul_of_nonneg_left ha (sq_nonneg ‖z‖)

end XY.Square.Pivot
