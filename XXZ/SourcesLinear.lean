module

public import XXZ.SourcesScaled
public import XXZ.CurvatureLinear

/-!
# Positivity and exact leading response for arbitrary profiles
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

def linear (d : Regime U p) (J : Marks d κ) (h : Interior X) (i : κ) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  (uniform_trans d J h i).linear 0

theorem linear_eq (d : Regime U p) (J : Marks d κ) (h : Interior X) (i : κ) (Y : κ → ℝ) :
    linear d J h i Y = deriv (fun x : ℝ => transverse d J X (x • Y) i) 0 :=
  (uniform_trans d J h i).origin Y

theorem first (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (h : Interior X) (Y : κ → ℝ) (i : κ) (ha : longitudinal d J X 0 i = 1) :
    Tendsto (fun x : ℝ => transverse d J X (x • Y) i / x) (𝓝[≠] 0)
      (𝓝 (linear d J h i Y)) := by
  rw [linear_eq]
  exact (radial_all d J hm h Y i ha).first

theorem second (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (h : Interior X) (Y : κ → ℝ) (i : κ) (ha : longitudinal d J X 0 i = 1) :
    Tendsto (fun x : ℝ => 2*(longitudinal d J X (x • Y) i - 1)/x^2) (𝓝[≠] 0)
      (𝓝 (-(linear d J h i Y)^2)) := by
  rw [linear_eq]
  exact (radial_all d J hm h Y i ha).second

theorem linear_pos (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (h : Interior X) (hy : 0 ≤ Y) (i : κ) (ha : longitudinal d J X 0 i = 1) :
    0 ≤ linear d J h i Y := by
  apply ge_of_tendsto ((first d J hm h Y i ha).mono_left
    (nhdsGT_le_nhdsNE (a:=(0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  exact div_nonneg (transverse_nonneg d J hm X (smul_nonneg hx.le hy) i) hx.le

end XY.Square.Sources
