module

public import XXZ.BandsPoint

/-!
# The three powers and four strictly positive frequencies used by the spectral certificate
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

abbrev Slot := Fin 7
abbrev Values := Slot → ℝ

def frequency (k : Slot) : ℝ :=
  ![0,0,0,31/100,19/25,31/20,57/20] k

def channel (k : Slot) : ℝ → ℝ :=
  if k.val < 3 then fun x => x^(2*k.val) else Lines.kernel (frequency k)

theorem frequency_bound (h : 3 ≤ k.val) : 3/10 ≤ frequency k := by
  fin_cases k <;> norm_num [frequency] at *

theorem channel_regular (k : Slot) : Regular (channel k) := by
  unfold channel
  split
  · exact power _
  apply pole
  linarith only [frequency_bound (show 3 ≤ k.val by omega)]

theorem channel_pos (k : Slot) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ channel k x := by
  unfold channel
  split
  · positivity
  unfold Lines.kernel
  positivity

theorem channel_zero : channel 0 = 1 := by funext x; simp [channel]

theorem Controls.channel_cap (h : Controls w) (hk : k ≠ 0) : w (channel k) ≤ 6000000 := by
  by_cases he : k.val < 3
  · rw [channel,ite_eq_left he]
    rcases (show k.val = 1 ∨ k.val = 2 by omega) with e|e
    · rw [e]; exact h.second.trans (by norm_num)
    rw [e]; exact h.fourth.trans (by norm_num)
  rw [channel,ite_eq_right he]
  exact (h.pole (frequency_bound (by omega))).trans (by norm_num)

def erased (x y : ℝ) (w : Law) :=
  if x = 0 ∧ y = 0 then 0 else w 1

theorem Sound.tail (h : Sound M r x y w) : erased x y w ≤ 3 / max x y := by
  rw [erased]
  have hx := h.left.1
  have hy := h.right.1
  split
  · positivity
  rename_i hne
  have hp : 0 < max x y := by
    by_contra! hn
    rw [max_le_iff] at hn
    exact hne ⟨hn.1.antisymm hx,hn.2.antisymm hy⟩
  have hg := gap_max h.left h.right
  have hd := (sq_pos_of_pos hp).trans_le hg
  apply h.toControls.root hp (h.cap hp)
  exact div_le_div₀ (by norm_num) h.cost.2 (by positivity)
    (mul_le_mul_of_nonneg_left hg (by norm_num))

def lite (x y : ℝ) (w : Law) (k : Slot) := if k = 0 then erased x y w else w (channel k)

theorem Sound.nonnegative (h : Sound M r x y w) (k : Slot) : 0 ≤ lite x y w k := by
  rw [lite,erased]
  split
  · split
    · exact le_rfl
    exact h.pos fun _ _ => zero_le_one
  exact h.pos (channel_pos _)

end XY.Square.Bands
