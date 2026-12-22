module

public import XXZ.BandsCone

/-!
# Local products for the moments and vanishing beyond the odd order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}

theorem chain_ground (hg : Ground t K (2*K) L ψ) (q : Bool) (x : Site L) (n : ℕ) :
    chain t K q x n *ᵥ ψ = (liftCost t K ψ)^n *ᵥ axis q x *ᵥ ψ := by
  induction n with
  | zero => rw [pow_zero,one_mulVec,chain]
  | succ n ih =>
    rw [chain,adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      show _ = _ from hg.eigen,mulVec_smul,pow_succ',← mulVec_mulVec,← ih]
    rw [liftCost,shifted,sub_mulVec,smul_mulVec,one_mulVec]

theorem chain_adj (t K : ℝ) (q : Bool) (x : Site L) (n : ℕ) :
    (chain t K q x n)ᴴ = ((-1:ℂ)^n) • chain t K q x n := by
  induction n with
  | zero => rw [chain,adj,pow_zero,one_smul]
  | succ n ih =>
    rw [chain,ad_adjoint,(hamiltonian_hermitian _ _ _ _).eq,ih,adOp,adOp,
      Matrix.smul_mul,Matrix.mul_smul,← smul_sub,pow_succ]
    rw [mul_neg_one,neg_smul,← smul_neg,neg_sub]

theorem product (hg : Ground t K (2*K) L ψ) (q : Bool) (i j : Site L) (n m : ℕ) :
    two hg q (fun x => x^(n+m)) i j =
      (ev ψ ((chain t K q i n)ᴴ * chain t K q j m)).re := by
  have hh : (liftCost t K ψ)ᴴ = liftCost t K ψ := hg.positive.isHermitian
  rw [two,atOp_power,← br_ev ψ ((chain t K q i n)ᴴ * _),← mulVec_mulVec,← br_adj,chain_ground hg,chain_ground hg,
    br_adj,conjTranspose_pow,hh,mulVec_mulVec,← pow_add,br_adj,adj,
    mulVec_mulVec,mulVec_mulVec,br_ev]
  rfl

theorem one_sided (hg : Ground t K (2*K) L ψ) (q : Bool) (i j : Site L) (n : ℕ) :
    two hg q (fun x => x^n) i j = (ev ψ (axis q i * chain t K q j n)).re := by
  simpa only [zero_add,chain,adj] using product hg q i j 0 n

theorem odd_zero (hg : Ground t K (2*K) L ψ) (q : Bool) (ho : Odd n)
    (h : ¬Close n i j) : two hg q (fun x => x^n) i j = 0 := by
  have he := comm_spin q (light t K q j n i (fun e => h e.symm))
  have hw := ev_adjoint ψ (axis q i * chain t K q j n)
  rw [conjTranspose_mul,adj,chain_adj,ho.neg_one_pow,neg_one_smul,Matrix.neg_mul,
    he.eq,ev_neg] at hw
  have hh := congrArg Complex.re hw
  rw [Complex.neg_re,Complex.conj_re] at hh
  rw [one_sided]
  linarith

end XY.Square.Bands
