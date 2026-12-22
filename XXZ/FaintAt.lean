module

public import XXZ.FaintStation

/-!
# Vanishing first variation at each saturated site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

structure MaxAt (l : Road F p) (α : Vecs l) (j : Pts l) : Prop where
  soft : Soft l α
  unit : ∀ᶠ i in F, mass (α i) = 1
  reaches : Tendsto (fun i => (ev (α i) (ladder (j i) false)).re) F (𝓝 (half p))

theorem MaxAt.zero (h : MaxAt l α j₁) :
    Tendsto (fun i => shortfall p (α i) (j₁ i)) F (𝓝 0) := by
  have he := (h.reaches.const_mul 2).const_sub (magnetization p)
  rw [half,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self] at he
  refine he.congr' ?_
  filter_upwards [h.unit] with i hi
  rw [shortfall,hi,mul_one]

theorem MaxAt.stationary (h : MaxAt l α j₁) (ht : 0 < p.1) (hb : Soft l β) :
    Tendsto (fun i => derivative p (α i) (β i) (j₁ i)) F (𝓝 0) := by
  obtain ⟨D,hd,hu⟩ := hb.small.bound
  let B := (magnetization p+1)*D
  have hm : 0 ≤ magnetization p := M_nonneg ..
  have hn : 0 ≤ B := by unfold B; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := ε/(B+2)
  have hs : 0 < s := by unfold s; positivity
  have hz : s*(B+2) = ε := div_mul_cancel₀ _ (by positivity)
  have hh := sq_pos_of_pos hs
  have ha (x : ℝ) := (h.soft.add (hb.smul x)).mild.shortfall ht hh j₁
  filter_upwards [hu,h.zero.eventually (gt_mem_nhds hh),ha s,ha (-s)] with i hi hj hk hl
  rw [shortfall_add] at hk hl
  have h₁ : shortfall p (β i) (j₁ i) ≤ B :=
    (shortfall_le ..).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [Real.dist_eq,sub_zero,abs_lt]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hh.le
  have h₃ := congrArg (fun x => s*x) hz
  have h₄ := mul_pos hs he
  constructor <;> apply lt_of_mul_lt_mul_left _ hs.le <;>
    linarith only [h₂,h₃,h₄,show shortfall p (α i) (j₁ i) < s^2 from hj,hk,hl]

end XY.Square.Faint
