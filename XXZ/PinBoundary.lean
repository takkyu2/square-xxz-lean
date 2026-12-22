module

public import XXZ.PinToll

/-!
# A telescoping edge correction counts incoming seams
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {u w : Table (Site L)}

def credit (p : Parameters) (f : X ↪ Y) (y : Y) : ℝ :=
  if y ∈ Set.range f then 2*size p else 0

def delta (p : Parameters) (f : X ↪ Y) (u w : Table Y) (x y : Y) :=
  toll p (splice f u w) x y - toll p u x y + credit p f x - credit p f y

theorem outside {u w : Table Y} (p : Parameters) (hu : Valid u) (hw : Valid w)
    {g : X ↪ Y} {x y : Y} (hx : x ∉ Set.range g) : delta p g u w x y ≤ 0 := by
  rw [delta,credit,credit,ite_eq_right hx]
  by_cases hy : y ∈ Set.range g
  · rw [ite_eq_left hy]
    linarith only [(abs_le.mp (toll_abs p (splice_valid (f:=g) hu hw) x y)).2,
      (abs_le.mp (toll_abs p hu x y)).1]
  rw [ite_eq_right hy,toll_splice_left p hu hw hx hy]
  simp

def Pane (f : Site n ↪ Site L) := ∀ (i : Site n) (d : Bool), ¬seam n i d →
    f (i + project n (step d)) = f i + project L (step d)

theorem inside (p : Parameters) (hu : Valid u) (hw : Valid w) (hf : Pane f)
    (i : Site n) (d : Bool) :
    delta p f u w (f i) (f i + project L (step d)) ≤
      toll p (pull f w) i (i + project n (step d)) -
        toll p (pull f u) i (i + project n (step d)) +
          if seam n i d then 6*size p else 0 := by
  let y := f i + project L (step d)
  let j := i + project n (step d)
  have hi : f i ∈ Set.range f := ⟨i,rfl⟩
  have hj : f j ∈ Set.range f := ⟨j,rfl⟩
  rw [delta,credit,ite_eq_left hi]
  split
  · have he : 0 ≤ credit p f y := by
      unfold credit
      split <;> linarith only [size_nn p]
    linarith! only [he,(abs_le.mp (toll_abs p (splice_valid (f:=f) hu hw) (f i) y)).2,
      (abs_le.mp (toll_abs p hu (f i) y)).1,
      (abs_le.mp (toll_abs p (hw.restrict f) i j)).1,
      (abs_le.mp (toll_abs p (hu.restrict f) i j)).2]
  rename_i hd
  rw [← hf i d hd,toll_splice_right p hu hw hi hj,credit,
    ite_eq_left hj,toll_pull,toll_pull]
  linarith

end XY.Square.Pin
