module

public import XXZ.TetherRoute

/-!
# Transport of phase defects through arbitrary finite exchanges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}

theorem charge_one (C : ℕ → ℝ) (n : ℕ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {L : ℕ} {l r : SwapTail.Test (Site L)}, Control l r C → Control r l C →
      ∀ {q : Perm (Site L)}, Route n q → ∀ i : Edge L,
        Perron.charge l r ((stepAt i).trans q) ≤ b * (Perron.charge l r (stepAt i) + Perron.charge l r q) + ε := by
  obtain ⟨b,hb,hu⟩ := route_cap C 1 n (half_pos he)
  obtain ⟨a,ha,ht⟩ := route_cap C n 1 (half_pos he)
  refine ⟨max b a,lt_max_of_lt_left (zero_lt_one.trans_le hb),?_⟩
  intro L l r h g q hq i
  have h₁ := hu h (Run.edge (mem_univ i)) hq
    (fun j => Perron.dist l r j (stepAt i j)) (fun _ => dist_mem ..)
  have h₂ := ht g hq.reverse (Route.reverse (p:=stepAt i) (Run.edge (mem_univ i)))
    (fun j => Perron.dist l r (q.symm j) j) (fun _ => dist_mem ..)
  rw [read_reverse] at h₂
  have hn (p : Perm (Site L)) : 0 ≤ Perron.charge l r p :=
    read_pos h.left h.right _ fun _ => (dist_mem ..).1
  refine (charge_split h.left h.right _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change b * Perron.charge l r (stepAt i) + ε/2 + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right (le_max_left b a) (hn (stepAt i)),
    mul_le_mul_of_nonneg_right (le_max_right b a) (hn q)]

theorem charge_small (C : ℕ → ℝ) (n : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L : ℕ} {l r : SwapTail.Test (Site L)}, Control l r C → Control r l C →
      (∀ i : Edge L, Perron.charge l r (stepAt i) ≤ δ) →
      ∀ {q : Perm (Site L)}, Route n q → Perron.charge l r q ≤ ε := by
  have hz {ε : ℝ} (he : 0 < ε) {L : ℕ} (l r : SwapTail.Test (Site L)) : Perron.charge l r (Equiv.refl _) ≤ ε := by
    simpa [Perron.charge,readout,Perron.dist,discrepancy] using he.le
  induction n generalizing ε with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro L l r _ _ _ q hq
    cases hq
    exact hz he l r
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := charge_one C n (half_pos he)
    let d := ε/(4*b)
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨δ,hδ,hh⟩ := ih hd
    refine ⟨min d δ,lt_min hd hδ,?_⟩
    intro L l r hl hr hi q hq
    cases hq with
    | stay => exact hz he l r
    | @put n i q _ hq =>
      refine (h hl hr hq i).trans ?_
      have h₁ := hh hl hr (fun i => (hi i).trans (min_le_right _ _)) hq
      have h₂ := (hi i).trans (min_le_left _ _)
      have h₃ : d * (4*b) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) hb.le,h₃]

end XY.Square.Tether
