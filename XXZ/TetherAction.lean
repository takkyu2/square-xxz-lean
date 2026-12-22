module

public import XXZ.TetherBound

/-!
# Transpositions, word bounds, and the neutral insertion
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

theorem step_le (e : Edge L) (hr : 0 ≤ r) :
    perm (stepAt e) *ᵥ r ≤ (1 + pair e.1 (tip e) + pair (tip e) e.1) *ᵥ r := by
  have h : e.1 ≠ tip e := neighbor_ne L _ _
  intro σ
  rw [perm_col,add_mulVec,add_mulVec,one_mulVec,Pi.add_apply,Pi.add_apply,pair_col h,
    pair_col h.symm,stepAt,Function.comp_apply,SwapTail.turn_apply,SwapTail.turn_apply,
    Equiv.swap_comm (tip e)]
  have hs : 0 ≤ r σ := hr σ
  by_cases he : σ e.1 = σ (tip e)
  · rw [show σ ∘ Equiv.swap e.1 (tip e) = σ from funext (Equiv.apply_swap_eq_self he)]
    cases ht : σ (tip e) <;> simp [he.trans ht]
  cases hi : σ e.1 <;> cases hj : σ (tip e) <;> simp_all

theorem size_step (e : Edge L) : Size (perm (stepAt e)) 2 3 := by
  have hu := (((size_eye L).mono (Nat.zero_le 2) le_rfl).add
      (size_pair e.1 (tip e))).add (size_pair (tip e) e.1)
  refine ⟨by norm_num,perm_nn _,fun hl hr hh => (dot_incr hl (step_le e hr)).trans ?_⟩
  simpa only [show (1:ℝ)+1+1=3 by norm_num,avg] using hu.bound hl hr hh

theorem Route.size (h : Route n q) : Size (perm q) (2*n) (3^n) := by
  unfold Route at h
  induction h with
  | stay n =>
    rw [perm_id]
    exact (size_eye L).mono (Nat.zero_le _) (one_le_pow₀ (by norm_num))
  | @put n i d hi _ ih =>
    rw [perm_trans,pow_succ',show 2*(n+1) = 2+2*n by omega]
    exact (size_step i).mul ih

theorem pair_error (hl : Full l) (hr : Full r) (i j : Site L) :
    avg l r (pair i j) - avg (root l r) (root l r) (pair i j) ≤
      Perron.charge l r (SwapTail.turn i j) := by
  unfold avg dotProduct Perron.charge readout
  rw [← sum_sub_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hp := mul_nonneg (mul_pos (hl σ) (hr (SwapTail.turn i j σ))).le
    (dist_mem l r σ (SwapTail.turn i j σ)).1
  by_cases h : i = j
  · subst j
    rw [num_col,num_col]
    split
    · rw [← sq,root_sq hl hr,sub_self]
      exact hp
    simpa
  rw [pair_col h,pair_col h]
  split
  · exact dist_error hl hr _ _
  simpa using hp

end XY.Square.Tether
