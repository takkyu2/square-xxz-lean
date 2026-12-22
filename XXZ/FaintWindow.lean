module

public import XXZ.FaintBound
public import XXZ.FaintWedge

/-!
# Varying windows preserve the norm closure of soft states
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
variable {N : ι → ℕ}

structure Scope (l : Road F p) (N : ι → ℕ) : Prop where
  big : Tendsto N F atTop
  fits : ∀ᶠ i in F, N i ≤ l.L i

def avg (l : Road F p) (N : ι → ℕ) (i : ι) := wide (l.L i) (N i) false

theorem Scope.inj (h : Scope l N) :
    ∀ᶠ i in F, Function.Injective (windowMap (l.L i) (N i)) :=
  h.fits.mono fun _ hi => (embed hi).injective

theorem Scope.ratio (h : Scope l N) (a : ℝ) :
    Tendsto (fun i => a/volume (N i)) F (𝓝 0) :=
  tendsto_const_nhds.div_atTop (volume_atTop.comp h.big)

theorem Scope.cheap (h : Scope l N) (a : ℝ) :
    Tendsto (fun i => (a * magnitude (l.z i).1 (l.z i).2.1 (l.z i).2.2)/volume (N i)) F (𝓝 0) := by
  have he : Continuous (fun p : Parameters => a*magnitude p.1 p.2.1 p.2.2) := by
    unfold magnitude
    fun_prop
  exact ((he.tendsto _).comp l.close).div_atTop (volume_atTop.comp h.big)

theorem Scope.ad (h : Scope l N) (hv : Soft l α) :
    Mild l (fun i => avg l N i *ᵥ α i) := by
  apply hv.map (D:=1) (Eventually.of_forall fun _ => wide_norm ..)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.cheap 32)
  filter_upwards [h.inj] with i hi
  rw [free_delta]
  exact Tower.multiple hi _ _ _ (by norm_num)

theorem Scope.series (h : Scope l N) (hv : Soft l α) (c : ℝ) (n : ℕ) :
    Mild l (fun i => Tower.geom (avg l N i) c n *ᵥ α i) := by
  apply hv.map (D:=Tower.budget c n) (Eventually.of_forall fun _ => Tower.geom_norm (wide_norm ..) c n)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (h.cheap (48 * Tower.budget c n ^ 2))
  filter_upwards [h.inj] with i hi
  rw [free_delta]
  apply (Tower.bound (wide_norm ..) _ c n).trans
  have hm := mul_le_mul (Tower.normal hi)
    (Tower.single (l.L i) (N i) (l.z i).1 (l.z i).2.1 (l.z i).2.2 (h:=0) (by norm_num))
    (norm_nonneg _) (div_nonneg (by norm_num) (volume_pos _).le)
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (Tower.multiple hi _ _ _ (h:=0) (by norm_num)) hm) (sq_nonneg (Tower.budget c n))).trans_eq
  ring

end XY.Square.Faint
