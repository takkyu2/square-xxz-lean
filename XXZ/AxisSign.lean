module

public import XXZ.AxisLight

/-!
# Positive real neutral correlations for each periodic component after the spin rotation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

open CellOrder

theorem matrix_sign (hw : Repeats 1 ω) (h : Best t K s (cellMean 1 ω)) (ht : 0 < t)
    (hs : 0 ≤ s) (f : X ↪ Cell) (a b : Config X) (hab : countBits a = countBits b) :
    ‖ω (relabel f (matrixWord a b))‖ = (ω (relabel f (matrixWord a b))).re := by
  let w := relabel f (matrixWord a b)
  obtain ⟨T,hwk,hc⟩ := connects h ht hs f a b hab
  have hv := travel_zero h.1.1 hwk
  have hn := tendsto_pi_nhds.mp (tagged_limit hw) w
  have hu := hv.const_mul (volume 1)
  rw [mul_zero] at hu
  refine le_antisymm (sub_nonpos.mp (le_of_tendsto_of_tendsto
    (hn.norm.sub (re_limit hn)) hu ?_)) (Complex.re_le_norm _)
  filter_upwards [project_eventually_injective f,hc] with L hi hl
  let g := reduction L f hi
  have he := sign_error (n := tag ω L) (fun j => ensemble_family (tag_mem hw.1 L j)) g a b
  rw [tag_mean hw] at he
  have ha := slice_error (ensemble_family (sampleBox_mem h.1.1 L)) g a b (T L) (hl hi)
  simp only [w,tagged,relabel_comp]
  exact he.trans (mul_le_mul_of_nonneg_left ha (volume_pos 1).le)

theorem best_sign (hw : Repeats 1 ω) (h : Best t K s (cellMean 1 ω)) (ht : 0 < t)
    (hs : 0 ≤ s) (w : Word Cell) (h0 : charge w = 0) : ‖ω w‖ = (ω w).re :=
  neutral_norm_of hw.1 (fun f a b => matrix_sign hw h ht hs f a b) w h0

end XY.Square.Switch
