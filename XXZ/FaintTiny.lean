module

public import XXZ.FaintSmooth
public import XXZ.TimeVar

/-!
# Vectors of vanishing mass and the resolvent approximation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def Small (l : Road F p) (α : Vecs l) := ∃ D : ℝ, ∀ᶠ i in F, mass (α i) ≤ D

theorem Soft.small (h : Soft l α) : Small l α := h.size

theorem Small.bound (h : Small l α) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in F, mass (α i) ≤ D := by
  obtain ⟨D,hd⟩ := h
  exact ⟨|D|,abs_nonneg _,hd.mono fun _ hi => hi.trans (le_abs_self _)⟩

theorem Small.map (h : Small l α) (ha : ∀ᶠ i in F, ‖A₁ i‖ ≤ D) :
    Small l (fun i => A₁ i *ᵥ α i) := by
  obtain ⟨C,_,hc⟩ := h.bound
  refine ⟨D^2*C,?_⟩
  filter_upwards [hc,ha] with i hi hj
  exact (Pulse.mass_bound ..).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hj _)
    hi (mass_nonneg _) (sq_nonneg _))

theorem Tiny.small (h : Tiny l α) : Small l α := by
  unfold Tiny at h
  exact ⟨1,h.eventually (ge_mem_nhds zero_lt_one)⟩

theorem Tiny.map (h : Tiny l α) (ha : ∀ᶠ i in F, ‖A₁ i‖ ≤ D) :
    Tiny l (fun i => A₁ i *ᵥ α i) := by
  unfold Tiny at h ⊢
  have ht := h.const_mul (D^2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => mass_nonneg _) ?_ ht
  filter_upwards [ha] with i hi
  exact (Pulse.mass_bound ..).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hi _) (mass_nonneg _))

theorem Tiny.pair (h : Tiny l α) (hb : Small l β) :
    Tendsto (fun i => br (α i) (β i)) F (𝓝 0) := by
  obtain ⟨D,_,hd⟩ := hb.bound
  unfold Tiny at h
  have he := h.sqrt.mul_const √D
  rw [Real.sqrt_zero,zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hd] with i hi
  exact (Time.bound ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))

theorem Small.pair (h : Small l α) (hb : Tiny l β) :
    Tendsto (fun i => br (α i) (β i)) F (𝓝 0) := by
  have he := (Complex.continuous_conj.tendsto _).comp (hb.pair h)
  rw [map_zero] at he
  exact he.congr fun i => (br_flip _ _).symm

theorem Soft.smoothing (h : Soft l α) :
    ∃ β : Vecs l, Small l β ∧ Tiny l (fun i => β i - α i) ∧
      Tiny l (fun i => free (l.z i) (l.L i) *ᵥ β i) := by
  choose u hu hd hr using fun i => Faint.smoothing (l.z i) (α i)
  obtain ⟨a,ha⟩ := h.size
  exact ⟨u,⟨a,ha.mono fun i hi => (hu i).trans hi⟩,
    squeeze_zero (fun _ => mass_nonneg _) hd h.zero,squeeze_zero (fun _ => mass_nonneg _) hr h.zero⟩

end XY.Square.Faint
