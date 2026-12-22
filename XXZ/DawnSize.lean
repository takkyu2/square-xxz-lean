module

public import XXZ.DawnSafe

/-!
# Choosing the smallest cell at any fixed easy-axis coupling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {m e δ κ : ℝ} {B : ℕ} [NeZero B]

def Ready (t K m e a c : ℝ) (B : ℕ) [NeZero B] :=
  1 ≤ a ∧ 4000000*a ≤ c*B ∧ ∀ k : ℕ, Calm t K m e c (scale B k)

theorem prepare (h : Cusp.Base t K m) (hk : 2*t < K) (ha : 1 ≤ a) :
    ∃ e c : ℝ, ∃ B : ℕ, ∃ _ : NeZero B, 0 < e ∧ 100*e < m ∧ 0 < c ∧
      2 ≤ B ∧ Even B ∧ Ready t K m e a c B := by
  obtain ⟨e,δ,c,he,hm,hδ,_,hc,hd⟩ := Ice.abundant h
  have h₁ := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have h₂ := h₁.const_mul_atTop hc
  have h₃ := h₁.const_mul_atTop (sub_pos.mpr hk)
  obtain ⟨i,hi⟩ := eventually_atTop.mp
    (((hd.and (h₂.eventually (eventually_ge_atTop (4000000*a)))).and
      (h₃.eventually (eventually_ge_atTop 1))).and (eventually_ge_atTop 1))
  obtain ⟨⟨⟨_,hb⟩,_⟩,hx⟩ := hi i le_rfl
  refine ⟨e,c,2^i,inferInstance,he,hm,hc,?_,?_,ha,?_,?_⟩
  · simpa using pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) hx
  · exact even_two.pow_of_ne_zero (by omega)
  · simpa using hb
  intro k
  obtain ⟨⟨⟨hu,_⟩,hv⟩,_⟩ := hi (k+i) (by omega)
  simp only [scale,← pow_add]
  exact hu _ ⟨hk,le_rfl,by linarith⟩ (by
    push_cast
    exact hv.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (by norm_num))
      (by decide)) (sub_pos.mpr hk).le))

end XY.Square.Dawn
