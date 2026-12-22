module

public import XXZ.HarborEmpty

/-!
# Conditional probability of seeing a required letter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

abbrev Wish (L N : ℕ) := Finset (Fin N) × Record L
abbrev ListOf (L N : ℕ) := Finset (Wish L N)

def active (d : Wish L N) (u : Story L N) := ∃ i ∈ d.1, u i = some d.2

def good (P : ListOf L N) (u : Story L N) := ∀ d ∈ P, active d u

def spare (v : Story L N) (d : Wish L N) := d.1.filter fun i => v i = none

def enough (t K δ a : ℝ) (v : Story L N) (d : Wish L N) :=
  a ≤ (spare v d).card * (δ*rate t K d.2/4)

def gain (a : ℝ) := 1-Real.exp (-a)

theorem gain_pos (ha : 0 < a) : 0 < gain a :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem gain_lt (a : ℝ) : gain a < 1 := sub_lt_self _ (Real.exp_pos _)

theorem active_bound (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    {d : Wish L N} (hg : enough t K δ a v d)
    (h : ∀ i ∈ spare v d, AllowedAt E i d.2) :
    gain a * event (Crown.weight t K δ) E ≤
      event (Crown.weight t K δ) (fun u => E u ∧ active d u) := by
  let W := Crown.weight t K δ (L:=L) (n:=N)
  have hw (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk hd u).le
  have he (u : Story L N) (hu : E u) :
      E u ∧ active d u ∨ E u ∧ emptyAt d.2 (spare v d) u := by
    by_cases hl : active d u
    · exact Or.inl ⟨hu,hl⟩
    exact Or.inr ⟨hu,fun j hj hx => hl ⟨j,(mem_filter.mp hj).1,hx⟩⟩
  have hf := (empty_bound ht hk hd hs h).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hg)) (mass_nn hw _))
  have h₁ := (event_mono hw he).trans (event_union hw _ _)
  rw [gain,sub_mul,one_mul,sub_le_iff_le_add]
  exact h₁.trans (add_le_add le_rfl hf)

end XY.Square.Harbor
