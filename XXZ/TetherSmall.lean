module

public import XXZ.TetherRoot
public import XXZ.SwapBall

/-!
# A single source-size threshold for every bounded pair displacement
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

structure Data (z : Parameters) (s : ℝ) (C : ℕ → ℝ) (l r : SwapTail.Test (Site L)) : Prop where
  rays : ∃ F x, Size F 1 s ∧ Rays (base z L + F) x l r
  words : ∀ n, Budget l r n (C n)

theorem Data.soft (h : Data z s C l r) (ht : 0 < z.1) :
    mass (state l r) = 1 ∧ energy z.1 z.2.1 z.2.2 L (state l r) +
      boxPressure z.1 z.2.1 z.2.2 L * volume L ≤ s := by
  obtain ⟨F,x,hf,hr⟩ := h.rays
  exact trial ht hf hr

theorem pair_threshold (C : ℕ → ℝ) (n : ℕ) (a : ℝ) (ht : 0 < t) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L : ℕ} {z : Parameters} {s : ℝ} {l r : SwapTail.Test (Site L)},
      t ≤ z.1 → Near.magnitude z.1 z.2.1 z.2.2 ≤ a → s ≤ δ → Data z s C l r →
      ∀ {i j : Site L}, Close n i j →
        avg l r (pair i j) - avg (root l r) (root l r) (pair i j) ≤ ε := by
  obtain ⟨b,hb,h⟩ := charge_small (supply t a C) (2*n) he
  let d := 24 * |C 2| + 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min 1 (t*b^2/d),by positivity,?_⟩
  intro L z s l r hz ha hs hh i j hij
  obtain ⟨F,x,hf,hr⟩ := hh.rays
  have hu := hf.mono le_rfl (le_min_iff.mp hs).1
  have hl := control_of_budget ht hz ha hu hr hh.words
  have hl' := control_of_budget ht hz ha hu.flip (flip_rays hr) (fun n => budget_flip (hh.words n))
  obtain ⟨k,hk,hk'⟩ := around_walk hij.symm
  refine (pair_error hr.left hr.right i j).trans (h hl hl' ?_ (hk.run.increase hk'))
  intro e
  have h₁ := defect_sq ht hz hf hr (hh.words 2) e
  have h₂ := mul_le_mul_of_nonneg_right (show 24*C 2 ≤ d by unfold d; linarith [le_abs_self (C 2)]) hf.cost
  have h₃ := (le_div_iff₀ hd).mp (le_min_iff.mp hs).2
  have h₄ := le_of_mul_le_mul_left (h₁.trans (h₂.trans ((mul_comm _ _).trans_le h₃))) ht
  nlinarith only [h₄,hb]

end XY.Square.Tether
