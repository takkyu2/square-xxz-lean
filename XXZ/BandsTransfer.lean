module

public import XXZ.BandsPeak

/-!
# Transfer from one set of detecting boxes to every bulk minimizer at physical units
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open EasyAxis

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b : ℝ} {ω η : State} {F : Finset Cell}

theorem Witness.plane (h : Witness t K b ω) (ht : 0 < t) (hk : 0 < K)
    (hK : K ≤ 2*t) :
    2*b ≤ condensate ω := by
  have hw := h.1.min ht
  have hb := h.2 false hK
  change b ≤ Gram.weight (transverseKernel ω) at hb
  rw [x_weight hw.1 h.1.symm (half_rho ht hk.le hw)] at hb
  linarith

theorem Witness.axis (h : Witness t K b ω) (ht : 0 < t)
    (hK : 2*t ≤ K) :
    b ≤ bz ω := by
  rw [← checker_weight (h.1.min ht).1]
  exact h.2 true hK

theorem Detected.bulk (h : Detected t K a b) (ht : 0 < t) (hk : 0 < K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hw : Minimizes t K (2*K) ω) :
    (if K ≤ 2*t then 2*b else 0) + (if 2*t ≤ K then b else 0) ≤ intensity ω := by
  obtain ⟨η,hη⟩ := h.witness ht hk ha
  rw [EasyAxis.unique ht hk.le hw (hη.1.min ht),intensity]
  apply add_le_add
  · split
    · exact hη.plane ht hk ‹_›
    exact (condensate_range (hη.1.min ht).1).1
  split
  · exact hη.axis ht ‹_›
  exact (bz_range (hη.1.min ht).1).1

theorem in_units (ht : 0 < t) (hw : Minimizes t K (2*K) ω) :
    Minimizes (1/2) (K/(2*t)) (2*(K/(2*t))) ω := by
  have he (η : State) : 2*t*densityEnergy (1/2) (K/(2*t)) (2*(K/(2*t))) η =
      densityEnergy t K (2*K) η := by
    unfold densityEnergy
    field_simp
  refine ⟨hw.1,fun η hη => le_of_mul_le_mul_left ?_ (show 0 < 2*t by positivity)⟩
  rw [he,he]
  exact hw.2 _ hη

theorem Detected.physical (ht : 0 < t) (hk : 0 < K)
    (h : Detected (1/2) (K/(2*t)) a b) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hw : Minimizes t K (2*K) ω) :
    (if K ≤ 2*t then 2*b else 0) + (if 2*t ≤ K then b else 0) ≤ intensity ω := by
  have hb := h.bulk (by norm_num) (by positivity) ha (in_units ht hw)
  simpa only [show (2:ℝ)*(1/2)=1 by norm_num,div_le_one (by positivity : 0 < 2*t),
    one_le_div (by positivity : 0 < 2*t)] using hb

end XY.Square.Bands
