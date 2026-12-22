module

public import XXZ.BandsParcel

/-!
# A tile and its transpose have the same certified price
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}

def transposeGrid (F : Grid) : Grid := fun c d i j => F d c j i

theorem Sound.swap (h : Sound M r x y w) : Sound M r y x w := by
  have he : dispersion y x = dispersion x y := by simp [dispersion,add_comm]
  have hf (n) : expand M n y x = expand M n x y := by simp only [expand,basis_swap _ y x]
  refine ⟨h.toControls,h.cost,h.right,h.left,?_,by rw [hf,h.one],by rw [hf,h.three],by rw [hf,h.five]⟩
  rw [he,max_comm]
  exact h.cap

theorem OnGrid.swap (h : OnGrid n (screen P) M r F) : OnGrid n (screen P) M r (transposeGrid F) := by
  have he (x y : ℝ) : screen P y x = screen P x y := by funext k; simp only [screen,basis_swap _ y x]
  have hf (x y : ℝ) (v : Values) (w : Law) : offPeak v y x w = offPeak v x y w := by
    simp only [offPeak_eq,and_comm]
  intro c d i j hi hj
  obtain ⟨w,hw,hf'⟩ := h d c j i hj hi
  refine ⟨w,hw.swap,?_⟩
  rw [transposeGrid,hf',he,hf]

theorem block_swap (n I J : ℕ) (F : Grid) :
    block n I J (transposeGrid F) = block n J I F := by
  simp only [block,area,shift,transposeGrid]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => sum_comm

theorem Parcel.swap {Q : Bill} (h : Parcel P m I J Q) : Parcel P m J I Q := by
  intro ε hε
  filter_upwards [h ε hε] with n hh M r F he hr hg
  rw [← block_swap]
  exact hh _ _ _ he hr hg.swap

end XY.Square.Bands
