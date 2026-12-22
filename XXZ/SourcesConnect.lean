module

public import XXZ.ResponseSupport

/-!
# Strict positivity supplied by arbitrarily small single-site fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def Connect (F : Rop L) := ∀ (σ : Config (Site L)) (i : Site L), 0 < F σ (toggle i σ)

theorem toggle_ne (i : Site L) (σ : Config (Site L)) : σ ≠ toggle i σ := by
  intro h
  have hh := congrFun h i
  cases h' : σ i <;> simp [toggle,h'] at hh

theorem toggle_other {Y : Type} {j i : Y} (ρ : Config Y) (h : j ≠ i) :
    toggle i ρ j = ρ j := Function.update_of_ne h _ _

theorem connected (h : NN F) (hc : Connect F) (σ τ : Config (Site L)) : Perron.Path F σ τ := by
  suffices ∀ S : Finset (Site L), ∀ ρ : Config (Site L), (∀ i, i ∉ S → ρ i = τ i) →
      Perron.Path F ρ τ by exact this univ σ (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ρ he
    rw [show ρ = τ from funext fun i => he i (by simp)]
    exact .refl _ _
  | @insert i S hi ih =>
    intro ρ he
    by_cases ht : ρ i = τ i
    · apply ih
      intro j hj
      rcases eq_or_ne j i with hj'|hj'
      · rwa [hj']
      exact he j (by simp [hj,hj'])
    have hp : Perron.Path F ρ (toggle i ρ) := ⟨1,by rw [pow_one]; exact hc ρ i⟩
    refine hp.trans (ih _ ?_) h
    intro j hj
    rcases eq_or_ne j i with hj'|hj'
    · subst j
      simp only [toggle,Function.update_self]
      cases h₁ : ρ i <;> cases h₂ : τ i <;> simp_all
    rw [toggle_other ρ hj']
    exact he j (by simp [hj,hj'])

theorem positive (ht : 0 ≤ p.1) (hf : NN F) (hc : Connect F) :
    Perron.Positive (exp (Tether.base p L + F)) := by
  apply (field_metzler ht hf).positive
  intro a ha
  apply connected ha
  intro σ i
  have hn := toggle_ne i σ
  simp only [Perron.shift,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,hn,↓reduceIte,
    smul_zero,add_zero]
  exact add_pos_of_nonneg_of_pos (base_metzler ht L _ _ hn) (hc σ i)

end XY.Square.Sources
