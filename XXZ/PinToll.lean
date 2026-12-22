module

public import XXZ.PinSplice

/-!
# Oriented bond costs at a local replacement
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
variable {u w : Table Y} {j : X ↪ Y} {x y : Y}

def toll (p : Parameters) (u : Table Y) (x y : Y) :=
  -2*p.1*pair u x y + p.2.1*joint u x y - p.2.2*pair u x x/2

def size (p : Parameters) := 2*|p.1| + |p.2.1| + |p.2.2|

theorem size_nn (p : Parameters) : 0 ≤ size p := by unfold size; positivity

theorem toll_abs (p : Parameters) (hu : Valid u) (x y : Y) :
    |toll p u x y| ≤ size p := by
  have he (c : ℝ) (l : Word Y) : |c*(u l).re| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hu.bound _))
  have ht := he (-2*p.1) [(x,true),(y,false)]
  have hk := he p.2.1 [(x,true),(x,false),(y,true),(y,false)]
  have hm := he p.2.2 [(x,true),(x,false)]
  rw [show |-2*p.1| = 2*|p.1| by norm_num [abs_mul]] at ht
  rw [toll,size,pair,pair,joint]
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [hm,hk,ht,abs_add_le (-2*p.1*(u [(x,true),(y,false)]).re)
    (p.2.1*(u [(x,true),(x,false),(y,true),(y,false)]).re),abs_nonneg p.2.2]

theorem toll_splice_left (p : Parameters) (hu : Valid u) (hw : Valid w)
    (hx : x ∉ Set.range j) (hy : y ∉ Set.range j) :
    toll p (splice j u w) x y = toll p u x y := by
  unfold toll pair joint
  rw [splice_left hu hw (by simpa [sites] using And.intro hx hy),splice_left hu hw (by simpa [sites] using And.intro hx hy),
    splice_left hu hw (by simpa [sites] using hx)]

theorem toll_splice_right (p : Parameters) (hu : Valid u) (hw : Valid w)
    (hx : x ∈ Set.range j) (hy : y ∈ Set.range j) :
    toll p (splice j u w) x y = toll p w x y := by
  unfold toll pair joint
  rw [splice_right hu hw (by simpa [sites] using And.intro hx hy),splice_right hu hw (by simpa [sites] using And.intro hx hy),
    splice_right hu hw (by simpa [sites] using hx)]

theorem toll_pull (p : Parameters) (j : X ↪ Y) (u : Table Y) (x y : X) :
    toll p (pull j u) x y = toll p u (j x) (j y) := rfl

end XY.Square.Pin
