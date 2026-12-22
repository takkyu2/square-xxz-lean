module

public import XXZ.AxisPure

/-!
# Absence of one-body order at all easy-axis centers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

theorem no_M (ht : 0 < t) (hk : 2*t < K) : M t K (2*K) = 0 := by
  obtain ⟨ω,hω,he,_⟩ := M_attained t K (2*K)
  have hm := periodic_of_min hω.1 1
  obtain ⟨η,hη,hl,hp⟩ := peak (compact_min t K (2*K) 1) hm continuous_transverse transverse_mid
  change transverse ω ≤ transverse η at hl
  rw [he,transverse_eq hη.1.1,pure_zero ht hk ⟨hη,hp⟩,Complex.zero_re,mul_zero] at hl
  exact le_antisymm hl (M_nonneg ..)

theorem no_bec (ht : 0 < t) (hk : 2*t < K) (h : Minimizes t K (2*K) ω) :
    condensate ω = 0 := by
  refine le_antisymm (h.condensate_le.trans ?_) (condensate_range h.1).1
  rw [no_M ht hk]
  norm_num

theorem vanish (ht : 0 < t) (hk : 2*t < K) (h : Minimizes t K (2*K) ω) :
    Tendsto (corr ω 0) cofinite (𝓝 0) := by
  simpa only [no_bec ht hk h,Complex.ofReal_zero] using
    Instrument.pair_limit ht (by linarith : 0 ≤ K) h

end XY.Square.EasyAxis
