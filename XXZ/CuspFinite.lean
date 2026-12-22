module

public import XXZ.CuspUniform

/-!
# Uniform detector tolerance transferred to arbitrary normalized finite-box vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

variable {r ε δ κ : ℝ}

def lag (t K : ℝ) (v : Wave (Site L)) :=
  densityEnergy t K (2*K) (XY.averaged L v) + boxPressure t K (2*K) L

theorem finite (h : Base t κ r) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ K, Band t κ δ K → ∀ᶠ L : ℕ in atTop, ∀ v : Wave (Site L), mass v = 1 →
        lag t K v ≤ δ*(K-2*t) → |detector R (XY.averaged L v) - r^2| < ε := by
  filter_upwards [uniform h he] with R hR
  obtain ⟨δ,hd,hu,hh⟩ := hR
  refine ⟨δ,hd,hu,fun K hk => ?_⟩
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨N,hN,hv⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop,not_lt] at hv
  choose v hm hl hf using hv
  obtain ⟨ω,_,u,hup,hω⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => XY.averaged (N n) (v n)) (fun n => averaged_bound (hm _))
  have hp := hN.comp hup.tendsto_atTop
  have hx := averaged_limit (ψ:=fun i => v (u i)) hp (fun _ => hm _) hω
  have hr := ((continuous_densityEnergy t K (2*K)).continuousAt.tendsto.comp hω).add
    ((box_pressure_limit t K (2*K)).comp hp)
  have hs : Close t K δ ω := ⟨hx,le_of_tendsto' hr (fun _ => hl _)⟩
  have ha := (((continuous_detector R).continuousAt.tendsto.comp hω).sub_const (r^2)).abs
  exact (hh K hk ω hs).not_ge (ge_of_tendsto' ha fun _ => hf _)

end XY.Square.Cusp
