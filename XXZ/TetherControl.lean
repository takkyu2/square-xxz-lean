module

public import XXZ.PerronReadout
public import XXZ.SwapForm

/-!
# A two-sided tail estimate controls finite words of exchanges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}

def Route (n : ℕ) (p : Perm (Site L)) := Run univ n p

theorem reverse_edge (e : Edge L) : (stepAt e).symm = stepAt e := by
  ext σ x
  apply congrFun _ x
  apply (stepAt e).injective
  rw [Equiv.apply_symm_apply,flip_exchange e σ]

theorem Route.reverse (h : Route n p) : Route n p.symm := by
  unfold Route at h ⊢
  induction h with
  | stay => exact .stay _
  | @put n i d hi _ ih =>
    change Run univ (n+1) (d.symm.trans (stepAt i).symm)
    rw [reverse_edge]
    exact ih.cat (Run.edge hi)

structure Control (l r : SwapTail.Test (Site L)) (C : ℕ → ℝ) : Prop where
  left : Full l
  right : Full r
  tail : ∀ {n : ℕ} {q : Perm (Site L)}, Route n q → ∀ e : Edge L, ∀ b : ℝ, 1 < b →
    (b - 1) * ((l ᵥ* perm q) ⬝ᵥ excess r (stepAt e) b) ≤ C n

theorem bound_step (C : ℕ → ℝ) (n : ℕ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {L : ℕ} {l r : SwapTail.Test (Site L)}, Control l r C →
      ∀ {q : Perm (Site L)}, Route n q → ∀ e : Edge L, ∀ u, test u →
        readout l r (q.trans (stepAt e)) u ≤ b * readout l r q u + ε := by
  let b := 2 + |C n|/ε
  have hb : 1 < b := by unfold b; linarith [div_nonneg (abs_nonneg (C n)) he.le]
  have hh : C n ≤ (b-1)*ε := by
    unfold b
    rw [sub_mul,add_mul,div_mul_cancel₀ _ he.ne']
    linarith [le_abs_self (C n)]
  refine ⟨b,zero_lt_one.trans hb,?_⟩
  intro L l r h q hq e u hu
  refine (read_step h.left _ _ hu b).trans (add_le_add le_rfl ?_)
  exact le_of_mul_le_mul_left ((h.tail hq e b hb).trans hh) (sub_pos.mpr hb)

end XY.Square.Tether
