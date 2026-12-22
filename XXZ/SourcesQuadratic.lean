module

public import XXZ.SourcesWard
public import XXZ.CurvaturePrice

/-!
# The static curvature is the integrated linear response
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

def currentAt (d : Regime U p) (J : Marks d κ) (X Y : κ → ℝ) (t : ℝ) :=
  ∑ i, Y i * transverse d J X (t • Y) i

theorem current_support (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (X Y : κ → ℝ) (x y : ℝ) :
    (y-x)*currentAt d J X Y x ≤ price d J X (y • Y) - price d J X (x • Y) := by
  have he : (y-x)*currentAt d J X Y x =
      fee d J X (x • Y) X (y • Y) - fee d J X (x • Y) X (x • Y) := by
    rw [currentAt,mul_sum,fee,fee,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
  linarith only [he,support d J hm X (x • Y) X (y • Y)]

theorem current_cont (d : Regime U p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) (x : ℝ) : ContinuousAt (currentAt d J X Y) x := by
  unfold ContinuousAt currentAt
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  have hh := (uniform_trans d J hX i).cont (x • Y) Y
  have hd : Tendsto (fun t : ℝ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t-x) x by fun_prop).tendsto
  exact (hh.comp hd).congr fun t => by simp [sub_smul]

def form (d : Regime U p) (J : Marks d κ) (hX : Interior X) (Y : κ → ℝ) :=
  ∑ i, Y i * linear d J hX i Y

theorem Prepared.quadratic (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (Y : κ → ℝ) :
    Tendsto (fun t : ℝ => 2*(Sources.price d J X (t • Y) - ∑ i, X i)/t^2)
      (𝓝[≠] 0) (𝓝 (form d J hX Y)) := by
  have hh : Tendsto (fun t => currentAt d J X Y t / t) (𝓝[≠] 0) (𝓝 (form d J hX Y)) := by
    simp only [currentAt,form,Finset.sum_div,mul_div_assoc]
    exact tendsto_finsetSum _ fun i _ =>
      (first d J hm hX Y i (h.axis J hm hX i)).const_mul _
  have hd (x : ℝ) : HasDerivAt (fun t => Sources.price d J X (t • Y)) (currentAt d J X Y x) x :=
    Curvature.supported (current_support d J hm X Y) (current_cont d J hX Y x)
  simpa only [zero_smul,h.price J hm hX] using Curvature.integrate hd hh

end XY.Square.Sources
