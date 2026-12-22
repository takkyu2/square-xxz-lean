module

public import XXZ.PivotLock

/-!
# Consecutive comparison on arbitrary periodic ground vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem recover (hq : q ∈ Drive.qualified)
    (h : ∀ᶠ L in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), Good q k L s) :
    ∀ᶠ L in atTop, ∀ ψ, Ground q.1 q.2.1 q.2.2 L ψ →
      len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 3*tail k := by
  obtain ⟨η,hη,σ,hs⟩ := witness (Test:=fun L _ _ ψ =>
    len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 2*tail k) hq.1 h
  have hh : distance q η k ≤ 2*tail k := by
    apply le_of_tendsto' (distance_read hη σ k)
    intro j
    obtain ⟨E,-,-,he⟩ := hs j
    exact he
  let P := pointer k - pointer (k+1)
  have hg : Grade (-1) P := (pointer_grade k).sub (pointer_grade _)
  obtain ⟨f,hf,h₁,h₂⟩ := local_read (local_of_grade (hg.adj.times hg))
  have ha : IsOpen {ω | √(f ω) < 3*tail k} := isOpen_lt hf.sqrt continuous_const
  have hb (ω) (hw : Minimizes q.1 q.2.1 q.2.2 ω) : ω ∈ {ω | √(f ω) < 3*tail k} := by
    change √(f ω) < _
    rw [← h₂ q ω hw]
    change distance q ω k < _
    rw [distance_same (Drive.agree_of hq) hw hη]
    linarith only [hh,show 0 < tail k from down_pos _]
  filter_upwards [box_eventually hq.1 ha hb] with L hL ψ hg
  have he : √(f (inBox L ψ)) < 3*tail k := hL ψ hg
  rw [← h₁] at he
  simp only [P,Pi.mul_apply,Pi.star_apply,Pi.sub_apply,pointer_zero,Matrix.star_eq_conjTranspose,
    ev_square,Complex.ofReal_re] at he
  exact he.le

end XY.Square.Pivot
