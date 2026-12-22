module

public import XXZ.PinCompare

/-!
# A uniform finite-volume supporting line at a single pin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

theorem uniform (ht : 0 < p.1) (ha : magnetization p < a) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → Zone q.1 q.2.1 →
    ∀ L ≥ N, ∀ i : Site L, rate (gen q L) (W i) s < a := by
  by_contra! he
  let d := fun n : ℕ => (1:ℝ)/(n+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hdist hzone L hl i hi using fun n => he (d n) n (hd n)
  have hv : Tendsto z atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le) hz
  let U := Ultrafilter.of (atTop (α:=ℕ))
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let q : Net U p := ⟨L,z,(tendsto_atTop_mono hl tendsto_id).mono_left hu,
    hv.mono_left hu,Eventually.of_forall hzone⟩
  have hm := (q.upper ht).trans_lt ha
  have hp : Tests U (fun i => W (0:Site (q.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  obtain ⟨s,hs,hs'⟩ := (q.whole.order hp).below hm
  obtain ⟨n,hn,hg⟩ := (hs'.and ((hz.eventually (ge_mem_nhds hs)).filter_mono hu)).exists
  have hx := rate_mono (gen_base (hzone n) (L n)) (probe_W (i n)) (hd n) hs hg
  rw [rate_site (hzone n) hs (i n) 0] at hx
  exact hn.not_ge ((hi n).trans hx)

end XY.Square.Pin
