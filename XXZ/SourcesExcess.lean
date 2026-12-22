module

public import XXZ.SourcesNorm
public import XXZ.SourcesMean
public import XXZ.AimUniform
public import XXZ.PinUpper

/-!
# Cooling after adding a weak source costs vanishing total energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

theorem peak_bound (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X Y : κ → ℝ) :
    |Pin.peak (generator p s P X Y)| ≤ amplitude s X Y := by
  have h := perturbation hs p P X Y
  have ha := gen_herm p s P X Y
  apply abs_le.mpr
  constructor
  · obtain ⟨v,hv,he⟩ := (gen_base hp L).zero
    have hh := ev_le v hv (Pin.gen p L) (generator p s P X Y)
    rw [norm_sub_rev] at hh
    linarith only [he,hh,h,(peak_spec ha).1 v hv]
  apply peak_le ha
  intro v hv
  exact (show _ ≤ _ by linarith only [h,gen_nonpos p hv,ev_le v hv (generator p s P X Y) (Pin.gen p L)])

theorem excess (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X Y : κ → ℝ)
    (ψ : Wave (Site L)) (hv : mass ψ = 1)
    (he : (ev ψ (generator p s P X Y)).re = Pin.peak (generator p s P X Y)) :
    energy p.1 p.2.1 p.2.2 L ψ + boxPressure p.1 p.2.1 p.2.2 L * volume L ≤ 2*amplitude s X Y := by
  have hh := (ev_le ψ hv (generator p s P X Y) (Pin.gen p L)).trans (perturbation hs p P X Y)
  rw [he,gen_ev p hv,bottom_eq] at hh
  linarith only [hh,(abs_le.mp (peak_bound hp hs P X Y)).1]

theorem moment_bound (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X Y : κ → ℝ)
    (i : Site L) (hr : 0 < r) (h : ∀ ψ : Wave (Site L), mass ψ = 1 →
      2*‖ev ψ (ladder i false)‖ < a +
        (energy p.1 p.2.1 p.2.2 L ψ + boxPressure p.1 p.2.1 p.2.2 L * volume L)/r) :
    2 * ‖moment p s P X Y i false‖ ≤ a + 2*amplitude s X Y/r := by
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply cold_norm
  intro ψ hv he
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact (h _ hv).le.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (excess hp hs P X Y ψ hv he) hr.le))

theorem moment_diff (hp : Zone p.1 p.2.1) (hs : 0 ≤ s) (P : κ → Site L) (X Y : κ → ℝ)
    (i j : Site L) (h : ∀ ψ : Wave (Site L), mass ψ = 1 →
      energy p.1 p.2.1 p.2.2 L ψ + boxPressure p.1 p.2.1 p.2.2 L * volume L ≤ 2*amplitude s X Y →
      ‖ev ψ (ladder i false) - ev ψ (ladder j false)‖ ≤ ε) :
    ‖moment p s P X Y i false - moment p s P X Y j false‖ ≤ ε := by
  rw [moment,moment,← map_sub]
  apply cold_norm
  intro ψ hv he
  rw [ev_sub]
  exact h _ hv (excess hp hs P X Y ψ hv he)

end XY.Square.Sources
