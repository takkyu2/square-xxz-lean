module

public import XXZ.LoomRates
public import XXZ.Sheet.Strip.Turn

/-!
# Checking the symmetric part of the trial matrix by packed rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open Contraction
open SquareBand.Gram

namespace Bid

variable {s : Bid n} {i j : ℕ}

def turned (s : Bid n) := turnRows 27 n 11 ((List.range n).map s.J)

def onePoint (n i a : ℕ) : ℤ :=
  if i < n then 2*(a:ℤ)^2 * (2:ℤ)^(32*i) else 0

def skewTest (s : Bid n) (i : ℕ) : Bool :=
  direct 27 32 n 11 (s.J i) + direct 27 32 n 11 (s.turned[i]?.getD 0)
    == onePoint n (s.P i) s.a - onePoint n (s.Q i) s.b

theorem turned_eq (h : s.Fits) (hi : i < n) (hj : j < n) :
    entry 27 (s.turned[i]?.getD 0) j = s.Jn i j := by
  have hoper := turnRows_entry (xs:=(List.range n).map s.J) (by simp) h.size hi hj 27
  rw [List.getElem?_map,List.getElem?_eq_getElem (show j < (List.range n).length by simpa),List.getElem_range,
    Option.map_some,Option.getD_some] at hoper
  exact congrArg (fun a : ℕ => (a:ℤ)-(2^26:ℕ)) hoper

theorem single_form (a i n : ℕ) :
    form 32 n (fun j => if i = j then 2*(a:ℤ)^2 else 0) = onePoint n i a := by
  simp only [form,ite_mul,zero_mul,sum_ite_eq,mem_range,onePoint]

theorem skew_forms (h : s.Fits) (hi : i < n) (he : s.skewTest i) :
    form 32 n (fun j => s.Jn i j + s.Jn j i) = form 32 n (s.Outside i) := by
  simp only [skewTest,beq_iff_eq,direct_eq (show 0 < 32 by decide)
    (show 27 ≤ 32 by decide) h.size] at he
  rw [form_add,add_comm]
  have ht : form 32 n (s.Jn i) =
      ∑ j ∈ range n, entry 27 (s.turned[i]?.getD 0) j * (2:ℤ)^(32*j) :=
    sum_congr rfl fun j hj => by rw [turned_eq h hi (mem_range.mp hj)]
  rw [ht]
  refine he.trans ?_
  simp only [← single_form,Outside,form,sub_mul,sum_sub_distrib]

theorem form_inj {f g : ℕ → ℤ} (hl : ∀ i < n, |f i| < 2^31)
    (hr : ∀ i < n, |g i| < 2^31) (he : form 32 n f = form 32 n g)
    (hi : i < n) : f i = g i := by
  have hh (v : ℕ → ℤ) (hv : ∀ i < n, |v i| < 2^31) :
      (SquareBand.Gram.digit 32 ((2:ℤ)^31 * spaced 32 n + form 32 n v).toNat i:ℤ) = 2^31 + v i := by
    rw [← form_const (by decide : 0 < 32),← form_add]
    refine Lanes.read (fun k hk => ?_) hi
    have := abs_lt.mp (hv k hk)
    omega
  have hx := hh f hl
  rw [he,hh g hr] at hx
  exact (add_left_cancel hx).symm

theorem opposite_test (h : s.Fits) (he : Test.each n s.skewTest) : s.Opposite := by
  intro i j
  refine form_inj ?_ ?_ (skew_forms h i.isLt (Test.each_iff.mp he i)) j.isLt
  · intro l _
    have hh (k l : ℕ) : |s.Jn k l| ≤ 2^26 := scalar_bound (by decide : 0 < 27) _ _
    exact (abs_add_le ..).trans_lt ((add_le_add (hh _ _) (hh _ _)).trans_lt (by decide))
  intro l _
  have hm (k : ℕ) (hk : k ≤ 5000) : 0 ≤ 2*(k:ℤ)^2 ∧ 2*(k:ℤ)^2 ≤ 50000000 := by
    refine ⟨by positivity,?_⟩
    have ht : (k:ℤ) ≤ 5000 := by exact_mod_cast hk
    nlinarith
  have ha := hm s.a (by unfold Fits at h; omega)
  have hb := hm s.b (by unfold Fits at h; omega)
  unfold Outside
  split <;> split <;> rw [abs_lt] <;> omega

end Bid

end Board

end XY.Square.Weld.Loom
