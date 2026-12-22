module

public import XXZ.DecayW
public import XXZ.Stat
public import XXZ.Operation

/-!
# An inverse energy test on a single physical edge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}
variable {X : Type} [Fintype X] {h E : ℝ} {ψ φ : Wave (Site L)}

theorem phase_w (φ : Wave X) (x : X) :
    (ev φ (W x)).re = 2 * Mirror.phase (-Complex.I) φ x := by
  have he := ev_adjoint φ (ladder x true)
  rw [ladder_adj,Bool.not_true] at he
  rw [W,ev_smul,ev_sub,he,Mirror.phase]
  simp
  ring

theorem single_edge (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ) (hu : mass φ = 1) (x : Site L) (b : Bool) :
    t*(Mirror.phase (-Complex.I) φ x -
        Mirror.phase (-Complex.I) φ (x + project L (step b)))^2 ≤
      (ev φ (gapOp t K (2*K) h E L)).re := by
  refine le_trans ?_ (Mirror.source_gaussian hp ht hk hg
    (show -Complex.I * conj (-Complex.I) = 1 by simp) hu)
  let f (a : Bool) (z : Site L) :=
    Mirror.levy (-Complex.I) t K φ z (z + project L (step a))
  have hn (a z) : 0 ≤ f a z := by unfold f Mirror.levy; positivity
  apply le_trans _ (single_le_sum (f := fun a => ∑ z, f a z)
    (fun a _ => sum_nonneg (fun z _ => hn a z)) (mem_univ b))
  apply le_trans _ (single_le_sum (f := f b) (fun z _ => hn b z) (mem_univ x))
  exact le_add_of_nonneg_right (by positivity)

theorem probe (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ) (x : Site L) (b : Bool) :
    Perturbation (gapOp t K (2*K) h E L)
      ((t:ℂ) • (W x - W (x + project L (step b)))) (((2*t:ℝ):ℂ) • 1) := by
  refine Eventually.of_forall fun r => ?_
  let B := (t:ℂ) • (W x - W (x + project L (step b)))
  let C := ((2*t:ℝ):ℂ) • (1: Op (Site L))
  have hl : Instrument.Lower (gapOp t K (2*K) h E L - (r:ℂ) • B + (bend r:ℂ) • C) := by
    apply Instrument.Lower.normalize
    intro φ hu
    have he := single_edge hp ht hk hg hu x b
    unfold B C
    simp only [ev_add,ev_smul,ev_sub,ev_one,hu,Complex.add_re,Complex.sub_re,
      Complex.re_ofReal_mul,Complex.ofReal_re,phase_w,bend]
    have hh := mul_nonneg ht (sq_nonneg (Mirror.phase (-Complex.I) φ x -
      Mirror.phase (-Complex.I) φ (x+project L (step b)) - r))
    linarith only [he,hh,mul_nonneg (mul_nonneg ht (abs_nonneg r)) (sq_nonneg r)]
  intro v
  simpa only [ev_add,ev_sub,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,
    B,C] using hl v

theorem test (hp : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ)
    (hv : (ev φ (gapOp t K (2*K) h E L)).re ≤ 1) (x : Site L) (b : Bool) :
    (br φ (W x *ᵥ ψ)).re ≤
      (br φ (W (x + project L (step b)) *ᵥ ψ)).re + (1+t)/(2*t) := by
  have hb : ((t:ℂ) • (W x - W (x + project L (step b)))).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      conjTranspose_sub,(Ray.W_h _).eq,(Ray.W_h _).eq]
  have hu := (probe hp ht.le hk hg x b).hessian
    (show (ev ψ (gapOp t K (2*K) h E L)).re = 0 by rw [hg.ev_zero]; rfl) hb φ
  rw [smul_mulVec,br_smul,sub_mulVec,br_sub,ev_smul,ev_one,hg.unit,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re] at hu
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

end XY.Square.Decay
