module

public import XXZ.FaintMild

/-!
# Quadratic expectations on the closure in norm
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

theorem Small.add (h : Small l α) (g : Small l β) : Small l (fun i => α i + β i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨2*(a+b),?_⟩
  filter_upwards [ha,hb] with i hi hj
  exact (mass_add_le ..).trans (by gcongr)

theorem Small.smul (h : Small l α) (z : ℂ) : Small l (fun i => z • α i) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨‖z‖^2*a,?_⟩
  filter_upwards [ha] with i hi
  rw [mass_smul]
  gcongr

theorem Small.sub (h : Small l α) (g : Small l β) : Small l (fun i => α i - β i) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Tiny.add (h : Tiny l α) (g : Tiny l β) : Tiny l (fun i => α i + β i) := by
  unfold Tiny at *
  refine squeeze_zero (fun _ => mass_nonneg _) (fun _ => mass_add_le ..) ?_
  simpa using (h.add g).const_mul 2

theorem Tiny.smul (h : Tiny l α) (z : ℂ) : Tiny l (fun i => z • α i) := by
  unfold Tiny at *
  simp only [mass_smul]
  simpa using h.const_mul (‖z‖^2)

theorem Tiny.sub (h : Tiny l α) (g : Tiny l β) : Tiny l (fun i => α i - β i) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Tiny.symm (h : Tiny l (fun i => α i - β i)) : Tiny l (fun i => β i - α i) := by
  simpa using h.smul (-1)

theorem Tiny.form (h : Tiny l (fun i => α i - β i)) (hb : Small l β)
    (ha : ∀ᶠ i in F, ‖A₁ i‖ ≤ D) :
    Tendsto (fun i => (ev (α i) (A₁ i)).re - (ev (β i) (A₁ i)).re) F (𝓝 0) := by
  have hu : Small l α := by simpa using h.small.add hb
  have he := real_limit ((h.pair (hu.map ha)).add (hb.pair (h.map ha)))
  simp only [mulVec_sub,sub_br,br_sub,br_ev,sub_add_sub_cancel,Complex.sub_re,
    add_zero,Complex.zero_re] at he
  exact he

theorem Tiny.masses (h : Tiny l (fun i => α i - β i)) (hb : Small l β) :
    Tendsto (fun i => mass (α i) - mass (β i)) F (𝓝 0) := by
  simpa only [ev_one,Complex.ofReal_re] using
    h.form hb (A₁:=fun _ => 1) (D:=1) (Eventually.of_forall fun _ => (norm_one).le)

end XY.Square.Faint
