module

public import XXZ.AimMove

/-!
# A neighborhood estimate on the entire low-energy subspace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}

theorem uniform_phase (ht : 0 < t) (hk : |K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t))
    (i j : Cell) (he : 0 < ε) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q (t,K,μ) < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < s → ∀ x : Site L,
        ‖ev v (ladder (x + project L i) false) - ev v (ladder (x + project L j) false)‖ < ε := by
  have ha : Agree t K μ := by
    rcases hk with hk|⟨rfl,hn⟩
    · exact Selection.plane_agreement ht hk μ
    exact field_agree ht hn
  by_contra! h
  let e := fun n : ℕ => (1:ℝ)/(n+1)
  have hp (n) : 0 < e n := by unfold e; positivity
  have hz : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hdist ht' hk L hl v hv hc x hx using fun n => h (e n) n (hp n)
  have hu : Tendsto z atTop (𝓝 (t,K,μ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le) hz
  let l : Road atTop (t,K,μ) := ⟨L,z,tendsto_atTop_mono hl tendsto_id,hu,
    Eventually.of_forall fun i => ⟨ht' i,hk i⟩⟩
  have hs : Soft l v := by
    refine ⟨⟨1,Eventually.of_forall fun i => (hv i).le⟩,
      squeeze_zero (fun i => cost_nn ..) (fun i => ?_) hz⟩
    rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add]
    exact (hc i).le
  have hb := (moving hs (Eventually.of_forall hv) ht ha x i j).norm
  rw [norm_zero] at hb
  obtain ⟨n,hn⟩ := (hb.eventually (gt_mem_nhds he)).exists
  exact (hx n).not_gt hn

end XY.Square.Aim
