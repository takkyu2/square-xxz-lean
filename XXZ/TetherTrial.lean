module

public import XXZ.TetherBase

/-!
# Symmetric trial vector for an asymmetric ground state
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

theorem mass_lift (u : SwapTail.Test (Site L)) : mass (Perron.lift u) = u ⬝ᵥ u := by
  simp [mass,Perron.lift,dotProduct,sq_abs,← sq]

theorem ev_lift (u : SwapTail.Test (Site L)) (A : Rop L) :
    ev (Perron.lift u) (embed A) = (avg u u A:ℂ) := by
  rw [ev,lift_col,avg,dotProduct,Complex.ofReal_sum]
  simp [Perron.lift]

theorem budget_unit (hu : u ⬝ᵥ u = 1) (n : ℕ) : Budget u u n 1 := by
  intro d _
  have h := (moment_bound d (Perron.lift u)).trans_eq ((mass_lift u).trans hu)
  rw [pureMoments,← embed_word,ev_lift,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem base_value (hu : u ⬝ᵥ u = 1) (z : Parameters) :
    avg u u (base z L) = -(energy z.1 z.2.1 z.2.2 L (Perron.lift u) +
      boxPressure z.1 z.2.1 z.2.2 L * volume L) := by
  have h := Pin.gen_ev z ((mass_lift _).trans hu)
  rw [← base_embed,ev_lift,Complex.ofReal_re,Pin.bottom_eq] at h
  linarith only [h]

theorem base_zero (ht : 0 < z.1) (L : ℕ) :
    ∃ u : SwapTail.Test (Site L), 0 ≤ u ∧ u ≠ 0 ∧ base z L *ᵥ u = 0 := by
  let v := Pin.vector z L
  let u : SwapTail.Test (Site L) := fun σ => ‖v σ‖
  have hu : Perron.lift u = modulus v := rfl
  have hg := Pin.ground z L
  refine ⟨u,fun i => norm_nonneg _,?_,?_⟩
  · have hh : mass (Perron.lift u) = 1 := (mass_modulus v).trans hg.1
    intro h
    rw [mass_lift,h] at hh
    simp at hh
  have hh : embed (base z L) *ᵥ Perron.lift u = 0 := by
    have he := hg.modulus_eigen ht hg.eigen
    rw [base_embed,Pin.gen,add_mulVec,neg_mulVec,smul_mulVec,one_mulVec,hu]
    rw [show hamiltonian z.1 z.2.1 z.2.2 L *ᵥ modulus v = (Pin.bottom z L:ℂ) • modulus v from he,
      neg_add_cancel]
  rw [lift_col] at hh
  funext i
  exact Complex.ofReal_injective ((congrFun hh i).trans Complex.ofReal_zero.symm)

theorem eigen_nonneg (ht : 0 < z.1) (hf : NN F) (hr : Rays (base z L + F) x l r) : 0 ≤ x := by
  obtain ⟨u,hu,hn,he⟩ := base_zero ht L
  have h := dotProduct_mulVec l (base z L + F) u
  rw [add_mulVec,he,zero_add,hr.row,smul_dotProduct,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_left ((pos_products hr.left.nn (col_nn hf hu)).trans_eq h)
    (dot_gt hr.left hu hn)

end XY.Square.Tether
