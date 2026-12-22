module

public import XXZ.DecayMirror
public import XXZ.DecayGram

/-!
# Convexity and monotonicity along the odd subsequence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


theorem row_injective (b : Bool) : Function.Injective
    (fun n : ℕ => row b (-(2*(n:ℤ)+1)) 0) := by
  intro m n he
  cases b <;> simp [row] at he <;> omega

theorem odd_decreasing {a : Series t K (2*K) ω} (ha : ∀ i, PureField (a.p i)) (hr : Zone t K)
    (hk : 0 ≤ K) (he : ∀ i, Even ((a.p i).L+3)) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (b : Bool) : Antitone (axis ω b) := by
  have hl : Tendsto (axis ω b) atTop (𝓝 0) :=
    (tends_zero hr hw hm).comp ((row_injective b).tendsto_cofinite.mono_left atTop_le_cofinite)
  have hd : Monotone (fun n => axis ω b (n+1) - axis ω b n) := by
    apply monotone_nat_of_le_succ
    intro n
    have hv := midpoint ha hr hk he b n (n+1+1) 0
    rw [show -(n + ((n+1+1:ℕ):ℤ) + 1 : ℤ) = -(2*((n+1:ℕ):ℤ)+1) by omega] at hv
    change 2 * axis ω b (n+1) ≤ _ at hv
    linarith
  apply antitone_nat_of_succ_le
  intro n
  have hd' := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_zero] at hd'
  exact sub_nonpos.mp (ge_of_tendsto hd' ((eventually_ge_atTop n).mono fun _ hx => hd hx))

end XY.Square.Decay
