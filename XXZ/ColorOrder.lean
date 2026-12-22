module

public import XXZ.ColorNull
public import XXZ.PrismPressure

/-!
# Pricing inequalities between the two spin components in each half-plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {x y : ℕ} {v : List ℕ} {s : Plan} {l r : Terms}

structure Comparison where
  left : ℕ
  right : ℕ
  u : ℕ
  v : ℕ
  minus : Bool
  count : ℕ

def Comparison.obeys (c : Comparison) (D : Index) :=
  decide (label (D (idOf c.u)) = [(c.left,.x),(c.right,.x)]) &&
  decide (label (D (idOf c.v)) = [(c.left,.z),(c.right,.z)])

def Comparison.factor (c : Comparison) := alt (home c.left) * alt (home c.right)

def Comparison.part (c : Comparison) (q : Bool) : Terms :=
  let r := (c.count:ℤ) * c.factor
  let s := r * Dots.sign c.minus
  bif q then [(idx 0 (idOf c.v),r),(idx 0 (idOf c.u),s)]
    else [(idx 0 (idOf c.u),r),(idx 0 (idOf c.v),s)]

theorem two_point (w : World) {u p q : ℕ} {a : Dye}
    (h : label (D u) = [(p,a),(q,a)]) :
    spot w.ψ (point w (home p)) (point w (home q)) a =
      ((alt (home p) * alt (home q):ℤ):ℝ) * face D w u := by
  have hc : color w.L 0 * color w.L 0 = 1 := color_unit _
  simp only [spot,paint,face,read,h,place,List.map_cons,List.map_nil,Prod.map_apply,id_eq,run,
    mul_one,Int.cast_mul,alt_stagger,ink]
  rw [mul_mul_mul_comm (color w.L 0),hc,one_mul]

theorem prevalent (w : World) {q : Bool} (h : mainAxis q w.t w.K) (i j : Site w.L) :
    |spot w.ψ i j (if q then .x else .z)| ≤ spot w.ψ i j (if q then .z else .x) := by
  cases q
  · exact easy_plane w.hl w.ht w.hk h w.hg _ _
  change |spot w.ψ i j .x| ≤ spot w.ψ i j .z
  rw [abs_of_nonneg (positive_x w.hl w.ht w.hk w.hg _ _)]
  exact easy_axis w.hl w.ht h w.hg _ _

theorem Comparison.good {c : Comparison} (hc : c.obeys D) {q} (h : mainAxis q w.t w.K) (d) :
    0 ≤ suma (c.part q) (mon D w d) := by
  simp only [obeys,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ha := prevalent w h (point w (home c.left)) (point w (home c.right))
  have hu := two_point w hc.1
  have hv := two_point w hc.2
  have hz := Nat.cast_nonneg (α:=ℝ) c.count
  have aux (a b : ℝ) (hab : |a| ≤ b) : 0 ≤ c.count * (b + (Dots.sign c.minus:ℝ)*a) := by
    apply mul_nonneg hz
    cases c.minus <;> norm_num [Dots.sign] <;> linarith [le_abs_self a,neg_le_abs a]
  have hh := aux _ _ ha
  cases q <;>
    simp only [part,suma,Bool.cond_true,Bool.cond_false,total_cons,total_nil,at_idx,pow_zero,
      one_mul,add_zero,factor,Bool.false_eq_true,ite_false,ite_true,hu,hv] at hh ⊢ <;>
    push_cast at hh ⊢ <;> linarith only [hh]

end XY.Square.Dots.Prism
