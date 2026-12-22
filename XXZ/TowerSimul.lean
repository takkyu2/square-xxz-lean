module

public import XXZ.TowerHit
public import XXZ.Conditional
public import XXZ.FieldOrbit

/-!
# Simultaneous polarization at arbitrary sites with vanishing total excess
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

theorem simultaneous (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (n : ℕ) (he : 0 < ε) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → Zone q.1 q.2.1 →
      ∀ L ≥ N, ∀ j : Fin n → Site L, hit p q ε j := by
  by_contra! h
  let d := fun n : ℕ => (1:ℝ)/(n+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hdist hzone L hl j hj using fun n => h (d n) n (hd n)
  have hv : Tendsto z atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le) hz
  let U := Ultrafilter.of (atTop (α:=ℕ))
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let q : Net U p := ⟨L,z,(tendsto_atTop_mono hl tendsto_id).mono_left hu,
    hv.mono_left hu,Eventually.of_forall hzone⟩
  obtain ⟨i,hi⟩ := (q.attain ht ha he j).exists
  exact hj i hi

theorem local_attainment (ht : 0 < t)
    (hk : |K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) (n : ℕ) (he : 0 < ε) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q (t,K,μ) < s →
      0 < q.1 → |q.2.1| ≤ 2*q.1 → ∀ L ≥ N, ∀ j : Fin n → Site L,
      ∃ v : Wave (Site L), mass v = 1 ∧
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < ε ∧
        ∀ k, M t K μ - ε < 2 * (ev v (ladder (j k) false)).re := by
  have ha : Agree t K μ := by
    rcases hk with hk|⟨rfl,hn⟩
    · exact Selection.plane_agreement ht hk μ
    exact field_agree ht hn
  obtain ⟨s,N,hs,h⟩ := simultaneous (p:=(t,K,μ)) ht ha n he
  refine ⟨s,N,hs,?_⟩
  intro q hq hp hh L hl j
  obtain ⟨v,hv,hb,hm⟩ := h q hq ⟨hp,hh⟩ L hl j
  rw [bottom_eq,neg_mul,sub_neg_eq_add] at hb
  exact ⟨v,hv,hb,hm⟩

end XY.Square.Pin
