module

public import XXZ.DriveBounds

/-!
# Uniformly bounded analytic tests for all fixed window sizes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

structure Sandwich (l : Road (𝒰 : Filter ι) p) (β : Vecs l) (R : ℕ) (f : ℝ → ℝ) : Prop where
  analytic : Ray.Envelope f
  high : ∀ a, 0 < a → ∃ w : ℝ, |w| ≤ 1 ∧ w ≤ magnetization p ∧ f a ≤ a*w - w^2
  low : ∀ a, 0 < a → a * magnetization p - measure l R β ≤ f a
  test : ∀ a, 0 < a → ∀ α, UnitSoft l α → -a - measure l R α - 2*stepSize R ≤ f a

theorem sandwich (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (hb : UnitSoft l β) (hw : value l (wField l) β = magnetization p) (R : ℕ) :
    ∃ f, Sandwich l β R f := by
  obtain ⟨v,hv⟩ := maximize (score_bound l R (stepSize R) 2)
  obtain ⟨d,hu,hb'⟩ := clock_pair hv.1 hb
  have hy := as_peak hb' hw
  obtain ⟨G,hg,h₁,h₂⟩ := under_window d ht hp R
  obtain ⟨f,hf⟩ := hg.support (fun _ => 0)
  refine ⟨f,hf.analytic,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,hs,he⟩ := pulse_upper hf h₁ ha
    rw [score_value hs] at he
    exact ⟨_,value_w_one hs,value_w_cap ht hs,
      he.trans (sub_le_sub_left (measure_floor hs ht (Or.inl hp) R) _)⟩
  · intro a ha
    simpa only [hw] using pulse_lower hf ha hb' (h₂ _ (clear_peak ht (Or.inl hp) hy))
  intro a ha α hα
  have hk := pulse_lower hf ha hu (h₂ _ (hv.clear (stepSize_pos R) ht (Or.inl hp) hu hy))
  have hs := hv.2 α hα
  rw [score_value hα,score_value hv.1] at hs
  have hv' := abs_le.mp (value_w_one hv.1)
  have hn := (stepSize_pos R).le
  linarith only [hs,hk,mul_le_mul_of_nonneg_left hv'.2 hn,mul_le_mul_of_nonneg_left hv'.1 ha.le,
    mul_le_mul_of_nonneg_left (abs_le.mp (value_w_one hα)).1 hn]

variable {f₀ : ℝ → ℝ}

theorem Sandwich.upper (h : Sandwich l β R f₀) (ha : 0 < a) : f₀ a ≤ a := by
  obtain ⟨w,hw,_,he⟩ := h.high a ha
  exact he.trans ((sub_le_self _ (sq_nonneg _)).trans (mul_le_of_le_one_right ha.le (abs_le.mp hw).2))

theorem Sandwich.line (h : Sandwich l β R f₀) (ha : 2*magnetization p < a) :
    f₀ a ≤ a*magnetization p - magnetization p^2 := by
  have hm : 0 ≤ magnetization p := M_nonneg ..
  obtain ⟨w,_,hw,he⟩ := h.high a (by linarith)
  nlinarith only [he,sq_nonneg (magnetization p-w),mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hw)]

end XY.Square.Drive
