module

public import XXZ.SourcesSupport
public import XXZ.TowerSimul

/-!
# A common tilt costs no loss of the local transverse amplitude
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

def stretch (t : ℝ) := √(1+t^2)
def direction (t : ℝ) := ((1:ℂ) - t * Complex.I) / (stretch t:ℂ)

theorem stretch_pos (t : ℝ) : 0 < stretch t := by unfold stretch; positivity
theorem stretch_sq (t : ℝ) : stretch t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)
theorem stretch_zero : stretch 0 = 1 := by simp [stretch]

theorem direction_norm (t : ℝ) : ‖direction t‖ = 1 := by
  rw [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (stretch_pos _)]
  have hh : ‖(1:ℂ) - t * Complex.I‖ = stretch t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (stretch_pos _).le).mp
    rw [stretch_sq,Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  rw [hh,div_self (stretch_pos _).ne']

theorem direction_identity (t : ℝ) (z : ℂ) :
    (direction t * z).re - t * (direction t * z).im = stretch t * z.re := by
  simp only [direction,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,Complex.ofReal_im]
  field_simp [(stretch_pos t).ne']
  nlinarith only [congrArg (fun x : ℝ => x*z.re) (stretch_sq t)]

def orient (t : ℝ) (ψ : Wave (Site L)) := phased (fun _ => direction t) ψ

theorem orient_mass (t : ℝ) (ψ : Wave (Site L)) : mass (orient t ψ) = mass ψ := by
  simp [mass,orient,phased,wavePhase_norm _ (fun _ => direction_norm t)]

theorem orient_energy (p : Parameters) (t : ℝ) (ψ : Wave (Site L)) :
    energy p.1 p.2.1 p.2.2 L (orient t ψ) = energy p.1 p.2.1 p.2.2 L ψ := by
  rw [← total_pure,← total_pure,orient,← phase_moments _ (fun _ => direction_norm t)]
  have hh := unit_mul_conj (direction_norm t)
  simp [total,XY.total,countPairs,joint,XY.pair,rotate,wordPhase,
    show conj (direction t) * direction t = 1 from (mul_comm ..).trans hh]

theorem orient_ladder (t : ℝ) (ψ : Wave (Site L)) (i : Site L) :
    ev (orient t ψ) (ladder i false) = direction t * ev ψ (ladder i false) := by
  have hh := congrFun (phase_moments (fun _ => direction t) (fun _ => direction_norm t) ψ) [(i,false)]
  simpa [pureMoments,rotate,orient,wordPhase] using hh.symm

end XY.Square.Sources
