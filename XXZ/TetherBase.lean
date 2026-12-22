module

public import XXZ.TetherBound

/-!
# Shifted Hamiltonian and strict weights on exchanging bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}

def piece (z : Parameters) (e : Edge L) :=
  z.1 • (pair e.1 (tip e) + pair (tip e) e.1) +
  (-z.2.1) • (pair e.1 e.1 * pair (tip e) (tip e)) + (z.2.2/2) • pair e.1 e.1

def base (z : Parameters) (L : ℕ) := (∑ e : Edge L, piece z e) + Pin.bottom z L • (1 : Rop L)

theorem piece_embed (z : Parameters) (e : Edge L) :
    embed (piece z e) = -Near.term z.1 z.2.1 z.2.2 0 e.1 (tip e) := by
  simp only [piece,map_add,embed_smul,map_mul,embed_pair,Near.term,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_zero,zero_div,zero_smul]
  module

theorem base_embed (z : Parameters) (L : ℕ) : embed (base z L) = Pin.gen z L := by
  have he := Near.split z.1 z.2.1 z.2.2 0 L
  rw [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero] at he
  simp only [base,Pin.gen,map_add,map_sum,piece_embed,embed_smul,map_one,he,
    sum_neg_distrib,Fintype.sum_prod_type,tip]

theorem base_symm (z : Parameters) (L : ℕ) : (base z L).IsSymm := by
  apply embed_inj
  rw [embed_adj,base_embed,Pin.gen]
  simp [(hamiltonian_hermitian ..).eq]

theorem base_off (z : Parameters) (h : σ ≠ τ) :
    base z L σ τ = z.1 * ∑ e : Edge L, (if stepAt e σ = τ then (1:ℝ) else 0) := by
  have he : embed (base z L) =
      -gapOp z.1 z.2.1 z.2.2 0 (Pin.bottom z L) L := by
    rw [base_embed,Pin.gen,gapOp,fieldOp,Complex.ofReal_zero,zero_smul,
      sub_zero,neg_sub,sub_eq_add_neg,add_comm]
  let v : Wave (Site L) := Pi.single τ 1
  have hh := local_form (t:=z.1) (K:=z.2.1) (μ:=z.2.2) (h:=0) (E:=Pin.bottom z L)
    (show v σ = 0 by simp [v,h])
  have hv : (embed (base z L) *ᵥ v) σ = base z L σ τ := by
    simp [v,mulVec,dotProduct,embed_apply,Pi.single_apply]
  rw [← Complex.ofReal_re (base z L σ τ),← hv,he,neg_mulVec,Pi.neg_apply,Complex.neg_re,hh]
  simp [v,Pi.single_apply,apply_ite Complex.re]

theorem base_metzler (ht : 0 ≤ z.1) (L : ℕ) : Metzler (base z L) := by
  intro σ τ h
  rw [base_off z h]
  exact mul_nonneg ht (sum_nonneg fun i _ => by split <;> norm_num)

theorem base_bond (ht : 0 ≤ z.1) (e : Edge L) : bondBound (base z L) (stepAt e) z.1 := by
  intro σ h
  rw [base_off z h]
  apply le_mul_of_one_le_right ht
  refine le_trans (b:=if stepAt e σ = stepAt e σ then (1:ℝ) else 0) (by simp) ?_
  exact single_le_sum (f:=fun i => if stepAt i σ = stepAt e σ then (1:ℝ) else 0)
    (fun i _ => by split <;> norm_num) (mem_univ e)

end XY.Square.Tether
