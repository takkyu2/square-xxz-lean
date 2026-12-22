module

public import XXZ.PivotInduct

/-!
# Joint continuity of maximal order throughout the easy plane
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

theorem focus_zero : Tendsto focus atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => (down_pos _).le)
    (big.mono fun _ h => h.step_le) step_limit

theorem comparison (hq : q ∈ Drive.qualified)
    (h : ∀ᶠ k in atTop, ∀ᶠ L in atTop, Sources.Polarized p q (focus k) ε L) :
    magnetization p - ε ≤ magnetization q := by
  apply le_of_forall_gt
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  apply lt_of_le_of_lt _ hab
  obtain ⟨s,N,hs,hN⟩ := Pin.supporting hq.1 ha
  have hz : Tendsto (fun k => a + focus k ^ 2 / s) atTop (𝓝 a) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] using
      (((focus_zero.pow 2).div_const s).const_add a)
  apply ge_of_tendsto hz
  filter_upwards [h] with k hk
  obtain ⟨L,⟨ψ,hv,hc,hm⟩,hl⟩ := (hk.and (eventually_ge_atTop N)).exists
  have hh := hN q (by rwa [dist_self]) hq.1 (Drive.zone_of hq).bound L hl ψ hv 0
  rw [Faint.cost_eq,hv,mul_one,Pin.bottom_eq,neg_mul,sub_neg_eq_add] at hc
  exact ((hm.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))).trans hh.le).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hc hs.le))

theorem lower (hp : p ∈ ordered) : LowerSemicontinuousAt magnetization p := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [iteration ⟨⟨hp.1.1,Or.inl hp.1.2⟩,hp.2⟩ (sub_pos.mpr hc'),open_plane.mem_nhds hp.1] with q hq hz
  have hw : q ∈ Drive.qualified := ⟨hz.1,Or.inl hz.2⟩
  linarith only [hc,comparison hw (hq hw)]

theorem continuity (hp : p ∈ easyPlane) : ContinuousAt magnetization p := by
  rcases (show 0 ≤ magnetization p from M_nonneg ..).eq_or_lt with he|he
  · exact M_zero_continuous p he.symm
  exact continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨lower ⟨hp,he⟩,M_upper p⟩

theorem open_order : IsOpen ordered := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  filter_upwards [open_plane.mem_nhds hp.1,lower hp _ hp.2] with q hq hu
  exact ⟨hq,hu⟩

end XY.Square.Pivot
