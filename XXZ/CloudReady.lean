module

public import XXZ.CloudPanel

/-!
# Simultaneous tests on all subsets at a given scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}

theorem ready (ht : 0 < p.1) (hk : Band.Suitable p) (m : ℕ) (he : 0 < ε) (hε : ε ≤ 1) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ ε^2/100 → ∀ R ≥ R₀,
    s^(m+1)*(R+3:ℝ) < δ → (fee p+1)/pop (Site R) ≤ s^8 →
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → Zone q.1 q.2.1 →
    ∀ L ≥ N, Panel p q L R s ε ∧ fee q ≤ fee p + 1 := by
  obtain ⟨δ₁,h₁,g₁⟩ := Radius.power p ht hk m (ε^2/200) (by positivity)
  obtain ⟨δ₂,R₀,h₂,g₂⟩ := Drive.power p ht hk m ε he
  have hf : Continuous fee := by unfold fee magnitude; fun_prop
  obtain ⟨b,hb,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=p)) 1 zero_lt_one
  refine ⟨min δ₁ δ₂,R₀,lt_min h₁ h₂,?_⟩
  intro s hs ha R hr hh hv
  obtain ⟨r,N,h₃,h₄⟩ := g₁ s hs (R+2) (by push_cast; linarith only [(lt_min_iff.mp hh).1])
  obtain ⟨r',N',h₅,h₆⟩ := g₂ s hs R hr (lt_min_iff.mp hh).2
  refine ⟨min (min r r') b,max (max N N') R,lt_min (lt_min h₃ h₅) hb,?_⟩
  intro q hq hz L hl
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp hq
  obtain ⟨hl,hL⟩ := max_le_iff.mp hl
  have hu := h₄ q (lt_min_iff.mp hq).1 hz.pos hz.bound L (max_le_iff.mp hl).1
  have hw := h₆ q (lt_min_iff.mp hq).2 hz.pos hz.bound L (max_le_iff.mp hl).2
  have hfq : fee q ≤ fee p + 1 := by
    have hi := hf' hq'
    rw [Real.dist_eq] at hi
    linarith only [(abs_lt.mp hi).2]
  refine ⟨⟨hL,hs,ha,he,hε,(div_le_div_of_nonneg_right hfq (pop_pos _).le).trans hv,?_,?_⟩,hfq⟩
  · rintro v hv hc _ ⟨y,hy,rfl⟩
    rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add] at hc
    rw [norm_sub_rev]
    simpa only [zero_add] using (hu v hv hc 0 y hy).le
  intro v hv hc
  rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add] at hc
  rw [Pin.Net.wide_value]
  exact (hw v hv hc).le

end XY.Square.Cloud
