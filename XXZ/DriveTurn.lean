module

public import XXZ.DriveScore
public import XXZ.SourcesPhase

/-!
# A rotation of the local field preserving the cost and the neutral pressure test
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

open Sources

theorem turn_pair (t : ℝ) (v : Wave (Site L)) (x y : Site L) (o : Bool) :
    ev (orient t v) (ladder x o * ladder y (!o)) = ev v (ladder x o * ladder y (!o)) := by
  have h := congrFun (phase_moments (fun _ => direction t) (fun _ => direction_norm t) v)
    [(x,o),(y,!o)]
  have he := unit_mul_conj (direction_norm t)
  cases o <;> simpa [pureMoments,rotate,orient,wordPhase,wordOp,he,
    show conj (direction t) * direction t = 1 from (mul_comm ..).trans he] using h.symm

theorem turn_quad (t : ℝ) (v : Wave (Site L)) (R : ℕ) :
    Pulse.val (orient t v) (quad (wide L R false)) = Pulse.val v (quad (wide L R false)) := by
  rw [quad,Tower.wide_adj]
  simp only [Pulse.val,ev_add,wide,Matrix.smul_mul,Matrix.mul_smul,
    ev_smul,collective,sum_mul,mul_sum,ev_sum]
  have hp := fun x y => turn_pair t v x y true
  have hq := fun x y => turn_pair t v x y false
  simp only [Bool.not_false,Bool.not_true] at hp hq
  simp only [hp,hq]

theorem turn_w (t : ℝ) (v : Wave (Site L)) (x : Site L) :
    Pulse.val (orient t v) (W x) =
      (Pulse.val v (W x) + t*Pulse.val v (pauliX x)) / stretch t := by
  rw [← site_x,← site_w,ay_val,ay_val,ax_val,orient_ladder,Sources.direction]
  simp only [Complex.mul_im,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.one_im,Complex.one_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re]
  ring

theorem turn_mild (t : ℝ) (hu : Mild l α) : Mild l (fun i => orient t (α i)) := by
  obtain ⟨v,hv,he⟩ := hu
  refine ⟨fun i => orient t (v i),⟨by simpa only [orient_mass] using hv.size,?_⟩,?_⟩
  · simp only [cost_eq,orient_energy,orient_mass]
    simpa only [cost_eq] using hv.zero
  have hh (i) : orient t (v i)-orient t (α i) = orient t (v i-α i) := by
    funext σ
    simp [orient,phased,mul_sub]
  simpa only [Tiny,hh,orient_mass] using he

theorem turn_bound (t : ℝ) : stretch t - 1 ≤ t^2 := by
  nlinarith [stretch_sq t,sq_nonneg (stretch t-1)]

end XY.Square.Drive
