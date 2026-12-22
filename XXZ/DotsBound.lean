module

public import XXZ.DotsEquations
public import XXZ.DotsRotate

/-!
# Bounding the remainder of a spatial dual by its exact weighted one-norm
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def TableSum (f : ℕ → ℤ) : ℕ → Report
  | 0 => blank
  | n+1 => sumR (monomial n (f n)) (TableSum f n)

def normSum (D : Index) (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.mul (f n).natAbs (Nat.pow 3 ((D n)%16))) (normSum D f n)

theorem endpoint_length (n k : ℕ) : (endpoints n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [endpoints,List.length_cons,ih]

theorem value_bound (D : Index) (w : World) (i) :
    |value D w i| ≤ 3^(D i%16) := by
  simpa only [value,unpack,endpoint_length] using moment_bound w (unpack (D i))

theorem l1 (D : Index) (f) (n : ℕ) (w) :
    ∃ z, Means (value D w) (TableSum f n) z ∧ z ≤ normSum D f n := by
  induction n with
  | zero => exact ⟨0,means_blank,by simp [normSum]⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,(means_mono n (f n)).add hv,?_⟩
    change (f n:ℝ)*value D w n + v ≤ ((Int.natAbs (f n) * 3^(D n%16) + normSum D f n:ℕ):ℝ)
    push_cast
    apply add_le_add _ he
    apply (le_abs_self _).trans
    rw [abs_mul,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (value_bound ..) (abs_nonneg _)

theorem unit_near {D : Index} (hd : unpack (D 1) = [(0,step true)]) (w) :
    value D w 1 = -4 * target w := by
  have he := nearest w 0 true
  simpa [value,hd,moment,chain,link,point,add_zero] using he

theorem unit_far {D : Index} {i} (hd : unpack (D i) = [(0,(9,10))]) (w : World) (hi : w.Iso) :
    value D w i ≤ 0 := by
  have he : color w.L (point w 0) * color w.L (point w (9,10)) = -1 := by
    rw [paint,paint,stagger_zero,mul_one,← mul_assoc,color_unit,one_mul]
    norm_num [stagger]
  simpa only [value,hd,moment,chain,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,link] using marshall w hi he

def against (r : Report) (i k b : ℕ) :=
  sumR (mulR 3 r) (sumR (monomial i (-(k:ℤ))) (monomial 1 (-(b:ℤ))))

def finish (r : Report) (i k b : ℕ) (f) (n) :=
  closed (sumR (against r i k b) (mulR (-1) (TableSum f n)))

theorem pressure_test {D : Index} {r : Report} {i k b : ℕ} {f n}
    (h : Positive D r) (hc : finish r i k b f n)
    (hd : unpack (D 1) = [(0,step true)]) (hp : unpack (D i) = [(0,(9,10))]) :
    ∀ᶠ w in large, w.Iso → 4*(b:ℝ)*target w ≤ normSum D f n := by
  have hr : r.ok = true := by
    simp only [finish,closed,sumR,against,mulR,Bool.and_eq_true] at hc
    exact hc.1.1.1.1
  filter_upwards [h hr] with w hw hi
  obtain ⟨u,hu,hu'⟩ := hw hi
  obtain ⟨v,hv,hv'⟩ := l1 D f n w
  have he := (((hu.mul 3).add ((means_mono i (-(k:ℤ))).add
    (means_mono 1 (-(b:ℤ))))).add (hv.mul (-1))).done hc
  rw [unit_near hd] at he
  push_cast at he
  linarith only [he,hu',hv',mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k)
    (unit_far hp w hi)]

end XY.Square.Dots
