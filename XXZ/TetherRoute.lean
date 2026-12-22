module

public import XXZ.TetherControl

/-!
# Uniform absolute continuity along a bounded number of exchanges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}

theorem route_cap (C : ℕ → ℝ) (n m : ℕ) (he : 0 < ε) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {L : ℕ} {l r : SwapTail.Test (Site L)}, Control l r C →
      ∀ {p q : Perm (Site L)}, Route n p → Route m q → ∀ u, test u →
        readout l r (p.trans q) u ≤ b * readout l r p u + ε := by
  induction m generalizing n ε with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro L l r h p q hp hq u hu
    cases hq
    simp [he.le]
  | succ m ih =>
    obtain ⟨b,hb,h⟩ := ih (n+1) (half_pos he)
    have hb' := zero_lt_one.trans_le hb
    obtain ⟨c,hc,hc'⟩ := bound_step C n (div_pos (half_pos he) hb')
    let B := max 1 (b*c)
    refine ⟨B,le_max_left _ _,?_⟩
    intro L l r ht p q hp hq u hu
    have hz := read_pos ht.left ht.right p (show 0 ≤ u from fun i => (hu i).1)
    cases hq with
    | stay =>
      rw [Equiv.trans_refl]
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hz (le_max_left _ _)) he.le
    | @put m i d hi hd =>
      have h₁ := h ht (Run.cat hp (Run.edge hi)) hd u hu
      have h₂ := mul_le_mul_of_nonneg_left (hc' ht hp i u hu) hb'.le
      rw [mul_add,mul_div_cancel₀ _ hb'.ne'] at h₂
      have h₃ := mul_le_mul_of_nonneg_right (show b*c ≤ B from le_max_right _ _) hz
      change readout l r ((p.trans (stepAt i)).trans d) u ≤ _
      linarith only [h₁,h₂,h₃]

end XY.Square.Tether
