module

public import XXZ.BandAverage

/-!
# Quantifying spatial resolution by absolute, unnormalized energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def atRate (d : Clock l) (α : Vecs l) :=
  Faint.Small l α ∧ ∃ D : ℝ, ∀ᶠ i in F, Faint.cost (l.z i) (α i) ≤ D*d.s i

structure View (d : Clock l) (N : ι → ℕ) : Prop extends Scope l N where
  ax : ∀ α, atRate d α → Tendsto (fun i =>
    Pulse.val (α i) (Band.ax (avg l N i))-Pulse.val (α i) (pauliX 0)) F (𝓝 0)
  ay : ∀ α, atRate d α → Tendsto (fun i =>
    Pulse.val (α i) (Band.ay (avg l N i))-Pulse.val (α i) (W 0)) F (𝓝 0)

theorem atRate.add (h : atRate d α) (g : atRate d β) : atRate d (fun i => α i+β i) := by
  obtain ⟨h,a,ha⟩ := h
  obtain ⟨g,b,hb⟩ := g
  refine ⟨h.add g,2*(a+b),?_⟩
  filter_upwards [ha,hb] with i hi hj
  exact (cost_add ..).trans ((mul_le_mul_of_nonneg_left (add_le_add hi hj)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring))

theorem fast_rate (d : Clock l) (h : Faint.Small l α) :
    atRate d (fun i => d.fast i *ᵥ α i) := by
  obtain ⟨D,_,hd⟩ := h.bound
  refine ⟨h.map (A₁:=d.fast) (Eventually.of_forall d.fast_norm), D, ?_⟩
  filter_upwards [hd] with i hi
  apply (cold_energy _ _ (inv_pos.mpr (d.pos i))).trans
  rw [one_div,inv_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hi (d.pos i).le

theorem stop_rate (d : Clock l) (h : Faint.Small l α) :
    atRate d (fun i => d.stop 1 i *ᵥ α i) := by
  obtain ⟨D,hn,hd⟩ := h.bound
  refine ⟨h.map (A₁:=d.stop 1) (Eventually.of_forall (d.norm 1)), D, ?_⟩
  filter_upwards [hd,d.small] with i hi hj
  rw [d.one]
  apply (cold_energy _ _ (d.span_pos i)).trans
  rw [one_div,Clock.span,inv_inv,mul_comm]
  exact mul_le_mul hi (pow_le_of_le_one (d.pos i).le hj (by decide)) (by positivity) hn

theorem trial_rate (hu : Trial d α) : atRate d α := by
  refine ⟨hu.flat.small,1,?_⟩
  filter_upwards [hu.low.eventually (ge_mem_nhds zero_lt_one),d.small] with i hi hj
  rw [div_le_iff₀ (pow_pos (d.pos i) 6)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (d.pos i).le hj
    (by decide)) zero_le_one)

theorem atRate.soft (h : atRate d α) : Soft l α := by
  obtain ⟨h,a,ha⟩ := h
  exact ⟨h,squeeze_zero' (Eventually.of_forall fun _ => cost_nn ..) ha (by
    simpa using d.zero.const_mul a)⟩

end XY.Square.Band
