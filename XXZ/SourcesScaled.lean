module

public import XXZ.SourcesTranslate
public import XXZ.CurvatureUniform

/-!
# Uniform lines and the second-order circle law for arbitrary tilts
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

def Interior (X : κ → ℝ) := ∀ i, 0 < X i

theorem Interior.cone (h : Interior X) (Y : κ → ℝ) : ∃ r : ℝ, 0 < r ∧ Cone X (r • Y) := by
  have hu : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, |r*Y i| ≤ X i := by
    apply eventually_all.mpr
    intro i
    exact (show ContinuousAt (fun r : ℝ => |r*Y i|) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using h i))
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists

theorem radial_all (d : Regime U p) (J : Marks d κ) (hm : 0 < magnetization p)
    (h : Interior X) (Y : κ → ℝ) (i : κ) (ha : longitudinal d J X 0 i = 1) :
    Curvature.Radial (fun x : ℝ => longitudinal d J X (x • Y) i)
      (fun x : ℝ => transverse d J X (x • Y) i) := by
  obtain ⟨r,hr,hc⟩ := h.cone Y
  have hh := (radial d J hm hc i ha).scale (inv_ne_zero hr.ne')
  simpa only [smul_smul,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one] using hh

theorem uniform_trans (d : Regime U p) (J : Marks d κ) (h : Interior X) (i : κ) :
    Curvature.Uniform (fun Y => transverse d J X Y i) := by
  intro Y
  obtain ⟨r,hr,hc⟩ := h.cone Y
  let c := 2 / magnetization p
  refine ⟨‖(c:ℂ) * Complex.I‖ * 10,r,hr,?_⟩
  intro Z
  obtain ⟨g,hg,he⟩ := value_shift d J hc Z (fun a => J a i)
  refine ⟨fun z => ((c:ℂ)*Complex.I)*g z,⟨hg.diff.const_mul _,?_⟩,?_⟩
  · intro z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg.bound _ hz) (norm_nonneg _)
  intro t ht
  dsimp only
  rw [he _ (Curvature.real_in t ht),mul_assoc,Complex.re_ofReal_mul,Complex.I_mul_re]
  unfold transverse transPart c
  ring

end XY.Square.Sources
