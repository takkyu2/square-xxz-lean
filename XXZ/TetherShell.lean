module

public import XXZ.TetherBase
public import XXZ.TetherAction

/-!
# Locality of the transposition commutator in the real representation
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

theorem step_move (e : Edge L) (v : Wave (Site L)) :
    embed (perm (stepAt e)) *ᵥ v = move (Equiv.swap e.1 (tip e)) v := by
  funext σ
  rw [mulVec,dotProduct,sum_eq_single (stepAt e σ)]
  · simp [embed_apply,perm,stepAt,SwapTail.turn_apply,move]
  · intro τ _ ht
    simp [embed_apply,perm,Ne.symm ht]
  simp

theorem step_commute (e : Edge L) (hi : e.1 ≠ i) (hj : tip e ≠ i) (b : Bool) :
    Commute (embed (perm (stepAt e))) (ladder i b) := by
  change _ * _ = _ * _
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← mulVec_mulVec,← mulVec_mulVec,step_move,step_move]
  funext σ
  simpa [relabel,wordOp,Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm,move] using
    (move_word (Equiv.swap e.1 (tip e)) (Pi.single k 1) [(i,b)] σ).symm

theorem piece_commute (z : Parameters) (e d : Edge L) (h : d ∉ Near.touching e.1 (tip e)) :
    Commute (perm (stepAt e)) (piece z d) := by
  rw [Near.touching,mem_union,not_or] at h
  obtain ⟨ha,hb⟩ := Near.outside d h.1
  obtain ⟨hc,hd⟩ := Near.outside d h.2
  change _ * _ = _ * _
  apply embed_inj
  rw [map_mul,map_mul,piece_embed]
  exact ((Near.term_local z.1 z.2.1 z.2.2 0 d.1 (tip d) _
    (step_commute e ha hc) (step_commute e hb hd)).neg_right).eq

def core (z : Parameters) (e : Edge L) :=
  ∑ d ∈ Near.touching e.1 (tip e), piece z d

theorem bracket_core (z : Parameters) (e : Edge L) :
    Perron.bracket (perm (stepAt e)) (base z L) =
    Perron.bracket (perm (stepAt e)) (core z e) := by
  let P := perm (stepAt e)
  have he : (∑ d, Perron.bracket P (piece z d)) =
      ∑ d ∈ Near.touching e.1 (tip e), Perron.bracket P (piece z d) :=
    (sum_subset (subset_univ _) fun d _ h => sub_eq_zero.mpr (piece_commute z e d h).eq).symm
  simp only [Perron.bracket,P,Finset.sum_sub_distrib] at he
  simp only [Perron.bracket,base,core,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_one,one_mul,add_sub_add_right_eq_sub,Finset.sum_mul,Finset.mul_sum]
  exact he

theorem piece_bound (z : Parameters) (e : Edge L) :
    Bound (piece z e) 4 (Near.magnitude z.1 z.2.1 z.2.2) := by
  have hh (i j : Site L) := (size_pair i j).abs
  have hz (i j : Site L) := (hh i j).mono (show 2 ≤ 4 by decide) le_rfl
  have h := (((hz e.1 (tip e)).add (hz (tip e) e.1)).scale z.1).add
    (((hh e.1 e.1).mul (hh (tip e) (tip e))).scale (-z.2.1))
  apply (h.add ((hz e.1 e.1).scale (z.2.2/2))).mono le_rfl
  rw [Near.magnitude,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg z.2.2]

theorem core_bound (z : Parameters) (e : Edge L) :
    Bound (core z e) 4 (8 * Near.magnitude z.1 z.2.1 z.2.2) :=
  (bound_sum _ _ (piece_bound z)).mono le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Near.count _ _) (Near.positive ..).le)

end XY.Square.Tether
