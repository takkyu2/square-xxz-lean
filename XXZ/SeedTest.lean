module

public import XXZ.BootImprove
public import XXZ.CrossSlope
public import XXZ.DecayProbe

/-!
# A transverse gradient test for arbitrary edge weights on two parameter slices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

def signal (q : Box t K μ) (u : Wave (Site q.L)) (x : Site q.L) :=
  (br u (W x *ᵥ q.v)).re

def Gradient (q : Box t K μ) (a b : ℝ) : Prop :=
  ∀ (u : Wave (Site q.L)) (k : Bool) (f : Site q.L → ℝ),
    a * (∑ i, f i * (signal q u i - signal q u (i+project q.L (step k)))) ≤
      (ev u q.H).re + b * ∑ i, (f i)^2

theorem xy {q : Box t 0 μ} (hq : PureField q) (ht : 0 < t) :
    Gradient q (2*t*(amplitude q.state).re) (2*t) := PairDrive.trial hq ht

def testOp (t : ℝ) (k : Bool) (f : Site L → ℝ) :=
  (t:ℂ) • ∑ x, (f x:ℂ) • (W x - W (x+project L (step k)))

theorem perturb (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ) (k : Bool) (f : Site L → ℝ) :
    Perturbation (gapOp t K (2*K) h E L) (testOp t k f)
      (((2*t*∑ i, (f i)^2:ℝ):ℂ) • 1) := by
  refine Eventually.of_forall fun w => ?_
  let C := ((2*t*∑ i, (f i)^2:ℝ):ℂ) • (1: Op (Site L))
  have hl : Instrument.Lower (gapOp t K (2*K) h E L - (w:ℂ) • testOp t k f + (bend w:ℂ) • C) := by
    apply Instrument.Lower.normalize
    intro φ hu
    let F (d : Bool) (z : Site L) :=
      Mirror.levy (-Complex.I) t K φ z (z + project L (step d))
    have hn (d z) : 0 ≤ F d z := by unfold F Mirror.levy; positivity
    have he := (single_le_sum (f := fun d => ∑ z, F d z)
      (fun d _ => sum_nonneg (fun z _ => hn d z)) (mem_univ k)).trans
      (Mirror.source_gaussian hp ht hk hg (show -Complex.I * conj (-Complex.I) = 1 by simp) hu)
    unfold C testOp
    simp only [ev_add,ev_smul,ev_sub,ev_sum,ev_one,hu,Complex.add_re,Complex.sub_re,
      Complex.re_ofReal_mul,Complex.ofReal_re,Complex.re_sum,Decay.phase_w]
    rw [← neg_le_iff_add_nonneg',neg_sub,sub_le_iff_le_add]
    apply le_trans _ (add_le_add_right he _)
    simp only [mul_one,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hh := mul_nonneg ht (sq_nonneg (Mirror.phase (-Complex.I) φ x -
      Mirror.phase (-Complex.I) φ (x+project L (step k)) - w*f x))
    unfold F Mirror.levy bend
    linarith only [hh,mul_nonneg (div_nonneg hk (show (0:ℝ) ≤ 2 by norm_num))
      (sq_nonneg (Mirror.qz φ x + Mirror.qz φ (x+project L (step k)))),
      mul_nonneg (mul_nonneg ht (abs_nonneg w)) (sq_nonneg (w*f x))]
  intro v
  simpa only [ev_add,ev_sub,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,
    C] using hl v

theorem center {q : Box t K (2*K)} (hq : PureField q) (ht : 0 ≤ t)
    (hk : 0 ≤ K) (hp : Even (q.L+3)) : Gradient q (2*t) t := by
  intro u k f
  obtain ⟨E,he,hg⟩ := hq
  have hb : (testOp t k f).IsHermitian := by
    simp only [IsHermitian,testOp,conjTranspose_smul,conjTranspose_sum,
      Complex.star_def,Complex.conj_ofReal,conjTranspose_sub,(Ray.W_h _).eq]
  have hu := (perturb hp ht hk hg k f).hessian
    (show (ev q.v (gapOp t K (2*K) q.h E q.L)).re = 0 by rw [hg.ev_zero]; rfl) hb u
  simp only [testOp,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,br_smul,br_sum,
    br_sub,ev_smul,ev_one,q.unit,Complex.re_sum,Complex.re_ofReal_mul,Complex.sub_re,
    Complex.ofReal_re] at hu
  rw [he]
  unfold signal
  linarith only [hu]

end XY.Square.Seed
