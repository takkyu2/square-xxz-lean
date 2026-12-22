module

public import XXZ.DriveOptimal

/-!
# The supporting quadratic form on the norm closure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def centered (l : Road (𝒰 : Filter ι) p) (P : Ops l) (c : ℝ) : Ops l :=
  fun i => P i - c • 1

theorem value_centered (hp : Bound l P) (h : Faint.Small l α) (a : ℝ) :
    value l (centered l P a) α = value l P α - a * weight l α := by
  apply Tendsto.limUnder_eq
  simpa only [centered,Pulse.val_sub,Pulse.val_scale,Pulse.val_one] using
    (value_limit hp h).sub ((weight_limit h).const_mul a)

theorem UnitSoft.one (h : UnitSoft l α) : weight l α = 1 :=
  tendsto_nhds_unique_of_eventuallyEq (weight_limit h.1.small) tendsto_const_nhds h.2

theorem share_value (hp : Bound l P) (h : Faint.Small l β)
    (he : Tiny l (fun i => α i - β i)) : value l P α = value l P β := by
  have ha : Faint.Small l α := by simpa using he.small.add h
  obtain ⟨a,ha'⟩ := hp
  exact sub_eq_zero.mp (tendsto_nhds_unique ((value_limit ⟨a,ha'⟩ ha).sub (value_limit ⟨a,ha'⟩ h))
    (he.form h (A₁:=P) ha'))

theorem nonpositive (hp : Bound l P) (hn : ∀ β, UnitSoft l β → value l P β ≤ 0)
    (h : Mild l α) : value l P α ≤ 0 := by
  have hs := h.small
  obtain ⟨v,hv,hh⟩ := h
  rw [← share_value hp hs hh]
  rcases value_split hp hv with h|⟨β,hβ,he⟩
  · exact h.le
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (hn _ hβ)
    (ge_of_tendsto (weight_limit hv.small) (Eventually.of_forall fun _ => mass_nonneg _))

structure Face (l : Road (𝒰 : Filter ι) p) (P : Ops l) : Prop where
  bound : Bound l P
  herm : ∀ i, (P i).IsHermitian
  upper : ∀ α, Mild l α → value l P α ≤ 0

theorem Optimal.face (h : Optimal l P α) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian) :
    Face l (centered l P (value l P α)) ∧ value l (centered l P (value l P α)) α = 0 := by
  have hb : Bound l (centered l P (value l P α)) :=
    bsub hp (bscale (P:=fun _ => 1) ⟨1,Eventually.of_forall fun _ => norm_one.le⟩ _)
  refine ⟨⟨hb,fun i => (hh i).sub (scaled_h (by simp [IsHermitian]) _),?_⟩,?_⟩
  · intro β hβ
    apply nonpositive hb _ hβ
    intro v hv
    rw [value_centered hp hv.1.small,hv.one,mul_one]
    exact sub_nonpos.mpr (h.2 _ hv)
  rw [value_centered hp h.1.1.small,h.1.one,mul_one,sub_self]

end XY.Square.Drive
