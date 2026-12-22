module

public import XXZ.PrismOrbit

/-!
# Physical and reference time moments on a common ground state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Momentum

abbrev gap (w : World) := liftCost w.t w.K w.ψ

def spectral (w : World) (p : Cell) (n : ℕ) (a : Dye) :=
  (ev w.ψ (ink w 0 a * gap w ^ n * ink w p a)).re

theorem gen_apply (w : World) (A : Op (Site w.L)) :
    (w.t:ℂ) • ((gen w (ratio w) A) *ᵥ w.ψ) = gap w *ᵥ A *ᵥ w.ψ := by
  have h : (w.t:ℂ) ≠ 0 := by exact_mod_cast w.ht.ne'
  rw [gen,smul_mulVec,smul_inv_smul₀ h,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    actual,w.hg.eigen,mulVec_smul,gap,liftCost,shifted,sub_mulVec,
    smul_mulVec,one_mulVec]

theorem wave_apply (w : World) (p : Cell) (c : Dye) (n : ℕ) :
    (w.t:ℂ)^n • (wave w (ratio w) p c n *ᵥ w.ψ) =
      Complex.I • ((gap w)^n *ᵥ ink w p c *ᵥ w.ψ) := by
  induction n with
  | zero => rw [wave,smul_mulVec,pow_zero,pow_zero,one_smul,one_mulVec]
  | succ n ih =>
    rw [wave,pow_succ,← smul_smul,gen_apply w,← mulVec_smul,ih,mulVec_smul,pow_succ',
      ← mulVec_mulVec]

theorem wave_product (w : World) (p : Cell) (c : Dye) (n m : ℕ) :
    spectral w p (n+m) c = w.t^(n+m) * sample w (ratio w) p n m c := by
  have hh : (gap w)ᴴ = gap w := w.hg.positive.isHermitian
  have h := congrArg₂ br (wave_apply w 0 c n) (wave_apply w p c m)
  rw [smul_br,br_smul,← mul_assoc,map_pow,Complex.conj_ofReal,← pow_add,
    br_adj,mulVec_mulVec,br_ev,smul_br,br_smul,← mul_assoc,Complex.conj_I,
    neg_mul,Complex.I_mul_I,neg_neg,one_mul,br_adj,conjTranspose_pow,hh,mulVec_mulVec,
    ← pow_add,br_adj,herm,mulVec_mulVec,mulVec_mulVec,br_ev] at h
  rw [spectral,sample,← Complex.re_ofReal_mul,Complex.ofReal_pow,h]

theorem spin_cost (w : World) (q : Bool) (p : Cell) (n : ℕ) :
    stagger p * spectral w p n (if q then .z else .x) = 4 * modeCost w.hg q p n := by
  have hc : color w.L 0 * color w.L (Dots.point w p) = stagger p := by
    rw [paint,← mul_assoc,color_unit,one_mul]
  rw [spectral,ink,ink,Dots.point,project_zero,← hc,modeCost,Bands.coeff,Bands.two,atOp_power]
  have he := congrArg (fun B => (ev w.ψ B).re) (congrArg₂ (· * ·)
    (congrArg (· * (gap w)^n) (Spins.scaled q (0:Site w.L))) (Spins.scaled q (Dots.point w p)))
  simp only [Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul,two_smul,
    Matrix.mul_add,Matrix.add_mul,ev_add,Complex.add_re,Dots.point,gap] at he
  unfold gap Dots.point
  rw [mul_comm (color w.L 0),mul_assoc]
  rw [he,liftCost,shifted]
  ring

def channel (w : World) (d a : ℝ) : Moments :=
  fun n p => stagger (rep p) * ((1-a) * sample w d (rep p) (n/2) ((n+1)/2) .x +
    a * sample w d (rep p) (n/2) ((n+1)/2) .z) / (4*2^n)

theorem trial (w : World) : channel w 1 (1/3) = Spins.profile w := by
  funext n p
  have he := rotate_sample w 1 (rep p) (n/2) ((n+1)/2)
  simp only [channel,Spins.profile,Spins.label,Spins.score,← iso_sample,← he]
  ring

theorem channel_eq (w : World) (ht : w.t = 1/2) (a) :
    channel w (ratio w) a = moments w.hg a := by
  funext n p
  have hs : mixedCost w.hg a (rep p) n = mixedCost w.hg a p n :=
    (spatial_sym w.hl w.ht w.hg (power n) a).at_rep p
  have hw (c) : spectral w (rep p) n c =
      (1/2)^n * sample w (ratio w) (rep p) (n/2) ((n+1)/2) c := by
    have h := wave_product w (rep p) c (n/2) ((n+1)/2)
    rwa [show n/2+(n+1)/2=n by omega,ht] at h
  have hc (q) := spin_cost w q (rep p) n
  rw [channel,moments,← hs,mixedCost,← mul_div_cancel_left₀ (modeCost w.hg false _ _) (by norm_num : (4:ℝ) ≠ 0),
    ← mul_div_cancel_left₀ (modeCost w.hg true _ _) (by norm_num : (4:ℝ) ≠ 0),
    ← hc false,← hc true]
  simp only [hw,Bool.false_eq_true,ite_false,ite_true,div_pow,one_pow]
  ring

end XY.Square.Dots.Prism
