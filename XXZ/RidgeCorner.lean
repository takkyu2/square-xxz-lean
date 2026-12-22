module

public import XXZ.RidgeShell

/-!
# Uniform exponential control from the isotropic reference magnitude
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {k : ℕ} {m e d : ℝ}

theorem common (h : Cusp.Base (1/2) 1 m) :
    ∃ e c : ℝ, 0 < e ∧ 100*e < m ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ d, Shell d k → ∀ j ≥ k, Calm (1/2) (1+d) m e c (2^j) := by
  obtain ⟨e,δ,c,he,hm,hδ,_,hc,hd⟩ := Ice.abundant h
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp hd
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_mul_atTop hδ
  refine ⟨e,c,he,hm,hc,?_⟩
  filter_upwards [eventually_ge_atTop k₀,ht.eventually (eventually_ge_atTop 4)] with k hk ht'
  intro d hs j hj
  obtain ⟨hp,_,hl,hu⟩ := hs
  push_cast at hl hu
  have hx : d ≤ δ := by
    apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^k)^2 by positivity)
    refine hu.trans (le_trans ht' ?_)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) hδ.le
  apply h₀ j (hk.trans hj) _ ⟨by linarith,by linarith,by linarith⟩
  rw [show 1+d-2*(1/2:ℝ) = d by ring]
  push_cast
  exact hl.trans (by gcongr; norm_num)

def Gain (c : ℝ) :=
  ∀ᶠ k : ℕ in atTop, ∀ d, Shell d k → c*d ≤ width (1/2) (1+d)

theorem in_units (h : Gain c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t K, 0 < t → 1 < delta t K → delta t K < 1+δ →
      c*(delta t K-1) ≤ width t K / J t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨δ,hδ,hu,hs⟩ := dyadic_shell M
  refine ⟨δ,hδ,hu,fun t K ht hl hr => ?_⟩
  obtain ⟨k,hk,hp⟩ := hs (delta t K-1) (by linarith) (by linarith)
  have hx := hM k hk _ hp
  rw [show 1+(delta t K-1)=delta t K by ring] at hx
  exact hx.trans (normalize ht K)

end XY.Square.Ridge
