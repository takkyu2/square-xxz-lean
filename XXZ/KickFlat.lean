module

public import XXZ.KickClock
public import XXZ.FaintForms

/-!
# Trial wave functions surviving the long filtering time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type} {F : Filter ι} {l : Road F p}
  {α β γ : Vecs l} {P Q R S M₁ M₂ : Ops l} {m j : Pts l} {r₁ : ι → ℝ}
variable {d : Clock l} {n₁ n₂ : ℕ} {G H₁ H₂ : ∀ i, Wave (Site (l.L i)) → ℝ}

structure Flat (d : Clock l) (α : Vecs l) : Prop where
  unit : ∀ᶠ i in F, mass (α i) = 1
  still : Tiny l (fun i => d.stop 1 i *ᵥ α i - α i)

theorem Flat.small (h : Flat d α) : Faint.Small l α :=
  ⟨1,h.unit.mono fun _ hi => hi.le⟩

theorem Flat.held (h : Flat d α) (n : ℕ) :
    Tiny l (fun i => d.stop n i *ᵥ α i - α i) := by
  induction n with
  | zero =>
    unfold Tiny
    simp [d.pow 0, mass, tendsto_const_nhds]
  | succ n ih =>
    have he := (ih.map (A₁:=d.stop 1) (Eventually.of_forall (d.norm 1))).add h.still
    simpa only [mulVec_sub,mulVec_mulVec,d.plus,add_comm 1,sub_add_sub_cancel] using he

theorem Flat.soft_approx (h : Flat d α) :
    Soft l (fun i => d.stop 1 i *ᵥ α i) := by
  refine ⟨h.small.map (A₁:=d.stop 1) (Eventually.of_forall (d.norm 1)),?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => cost_nn ..) ?_
    (show Tendsto (fun i => 1 / d.span i) F (𝓝 0) from tendsto_const_nhds.div_atTop d.long)
  filter_upwards [h.unit] with i hi
  simpa only [hi,mul_one,d.one] using cold_energy (l.z i) (α i) (d.span_pos i)

structure Trial (d : Clock l) (α : Vecs l) : Prop where
  unit : ∀ᶠ i in F, mass (α i) = 1
  low : Tendsto (fun i => Faint.cost (l.z i) (α i) / d.s i ^ 6) F (𝓝 0)

theorem Trial.live (h : Trial d α) (n : ℕ) :
    Tendsto (fun i => (1 - mass (d.stop n i *ᵥ α i)) / d.s i ^ 2) F (𝓝 0) := by
  have he := h.low.const_mul (2*(n:ℝ))
  rw [mul_zero] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [h.unit] with i hi
    exact div_nonneg (sub_nonneg.mpr ((mass_short _ (d.norm n i)).trans_eq hi)) (sq_nonneg _)
  filter_upwards [h.unit] with i hi
  rw [Clock.stop,survives]
  have hh := cold_lower (l.z i) (α i) (n*d.span i+n*d.span i)
  rw [hi] at hh
  apply le_trans (div_le_div_of_nonneg_right (sub_le_comm.mp hh) (sq_nonneg _))
  exact le_of_eq (by have := d.pos i; unfold Clock.span; field_simp; ring)

theorem Trial.flat (h : Trial d α) : Flat d α := by
  refine ⟨h.unit,?_⟩
  have he := (h.live 1).mul d.sq0
  rw [zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => mass_nonneg _) ?_ he
  filter_upwards [h.unit] with i hi
  rw [div_mul_cancel₀ _ (sq_pos_of_pos (d.pos i)).ne', d.one]
  simpa only [hi] using cold_loss (l.z i) (α i) (d.span_pos i).le

end XY.Square.Kick
