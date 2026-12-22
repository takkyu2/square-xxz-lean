module

public import XXZ.CuspBase

/-!
# Linear energy tolerance for a fixed local window, uniform from the easy-axis side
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

def Band (t κ δ K : ℝ) :=
  2*t < K ∧ κ ≤ K ∧ K ≤ κ + δ

theorem uniform (h : Base t κ r) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ K, Band t κ δ K → ∀ ω, Close t K δ ω → |detector R ω - r^2| < ε := by
  filter_upwards [h.localize he] with R hR
  by_contra! hn
  let c (n : ℕ) := 1/((n:ℝ)+1)
  have hc (n) : 0 < c n := by unfold c; positivity
  have hc' (n) : c n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hz : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hk v hv hf using fun n => hn (c n) (hc n) (hc' n)
  obtain ⟨ω,g,_,hg,hl⟩ := ti_subseq (m:=v) (fun i => (hv i).1)
  have ht : Tendsto k atTop (𝓝 κ) := by
    have hq := hz.const_add κ
    rw [add_zero] at hq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun n => (hk n).2.1) (fun n => (hk n).2.2)
  have ha : Aligned t κ ω := by
    have he' := hz.comp hg.tendsto_atTop
    have hk' := ht.comp hg.tendsto_atTop
    refine ⟨min_close tendsto_const_nhds hk' he' hl (fun _ => hv _),?_⟩
    intro heq
    rw [heq] at hk'
    exact selects hk' (fun _ => (hk _).1) he' hl (fun _ => hv _)
  have hx := (((continuous_detector R).continuousAt.tendsto.comp hl).sub_const (r^2)).abs
  exact (hR ω ha).not_ge (ge_of_tendsto' hx (fun _ => hf _))

end XY.Square.Cusp
