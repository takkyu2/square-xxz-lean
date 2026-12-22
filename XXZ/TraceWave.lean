module

public import XXZ.TraceSpectral
public import XXZ.DotsIncident

/-!
# Factoring a time moment into two local commutator columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open scoped ComplexOrder

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

abbrev H (w : World) := hamiltonian w.t (2*w.t) (2*(2*w.t)) w.L

def deriv (w : World) (A : Op (Site w.L)) :=
  (w.t:ℂ)⁻¹ • adOp (H w) A

def wave (w : World) (p : Cell) (c : Dye) : ℕ → Op (Site w.L)
  | 0 => Complex.I • ink w p c
  | n+1 => deriv w (wave w p c n)

theorem deriv_apply (w : World) (hi : w.Iso) (A : Op (Site w.L)) :
    (w.t:ℂ) • ((deriv w A) *ᵥ w.ψ) = gap w *ᵥ A *ᵥ w.ψ := by
  have h : (w.t:ℂ) ≠ 0 := by exact_mod_cast w.ht.ne'
  rw [deriv,smul_mulVec,smul_inv_smul₀ h,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    show H w *ᵥ w.ψ = _ from (w.at_iso hi).eigen,mulVec_smul,gap,liftCost,shifted,sub_mulVec,
    smul_mulVec,one_mulVec]

theorem wave_apply (w : World) (hi : w.Iso) (p : Cell) (c : Dye) (n : ℕ) :
    (w.t:ℂ)^n • (wave w p c n *ᵥ w.ψ) =
      Complex.I • ((gap w)^n *ᵥ ink w p c *ᵥ w.ψ) := by
  induction n with
  | zero => rw [wave,smul_mulVec,pow_zero,pow_zero,one_smul,one_mulVec]
  | succ n ih =>
    rw [wave,pow_succ,← smul_smul,deriv_apply w hi,← mulVec_smul,ih,mulVec_smul,pow_succ',
      ← mulVec_mulVec]

def pieceCost (w : World) (p : Cell) (n m : ℕ) (c : Dye) :=
  (ev w.ψ ((wave w 0 c n)ᴴ * wave w p c m)).re

theorem wave_product (w : World) (hi : w.Iso) (p : Cell) (c : Dye) (n m : ℕ) :
    spectral w p (n+m) c = w.t^(n+m) * pieceCost w p n m c := by
  have hh : (gap w)ᴴ = gap w := (w.at_iso hi).positive.isHermitian
  have h := congrArg₂ br (wave_apply w hi 0 c n) (wave_apply w hi p c m)
  rw [smul_br,br_smul,← mul_assoc,map_pow,Complex.conj_ofReal,← pow_add,
    br_adj,mulVec_mulVec,br_ev,smul_br,br_smul,← mul_assoc,Complex.conj_I,
    neg_mul,Complex.I_mul_I,neg_neg,one_mul,br_adj,conjTranspose_pow,hh,mulVec_mulVec,
    ← pow_add,br_adj,herm,mulVec_mulVec,mulVec_mulVec,br_ev] at h
  rw [spectral,pieceCost,← Complex.re_ofReal_mul,Complex.ofReal_pow,h]

def score (w : World) (p : Cell) (n m : ℕ) :=
  pieceCost w p n m .x + pieceCost w p n m .y + pieceCost w p n m .z

theorem score_eq (w : World) (hi : w.Iso) (p : Cell) (n m : ℕ) :
    stagger p * w.t^(n+m) * score w p n m = 12 * mixedCost (w.at_iso hi) (1/3) p (n+m) := by
  rw [← average w hi,score,wave_product w hi,wave_product w hi,wave_product w hi,← mul_add,← mul_add,mul_assoc]

end XY.Square.Bands.Spins
