module

public import XXZ.PinBase

/-!
# The joint energy price and the Hermitian part of a complex source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def feed (T A B : Op X) (z w : ℂ) := T + z • A + w • B
def price (T A B : Op X) (x y : ℝ) := peak (feed T A B x y)

theorem feed_herm (ht : Base T) (ha : Probe A a) (hb : Probe B b) (x y : ℝ) :
    (feed T A B x y).IsHermitian :=
  (ht.herm.add (herm_scaled ha.herm x)).add (herm_scaled hb.herm y)

theorem feed_ready (ht : Base T) (ha : Probe A a) (hb : Probe B b)
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) : Ready (feed T A B z w) :=
  (ht.ready.add (ha.ready hz)).add (hb.ready hw)

theorem feed_part (ht : Base T) (ha : Probe A a) (hb : Probe B b) (z w : ℂ) (β : ℝ) :
    ((β:ℂ) • feed T A B z w)ᴴ + (β:ℂ) • feed T A B z w =
      (2:ℂ) • ((β:ℂ) • feed T A B z.re w.re) := by
  simp only [feed,conjTranspose_smul,conjTranspose_add,Complex.star_def,Complex.conj_ofReal,
    ht.herm.eq,ha.herm.eq,hb.herm.eq]
  rw [← smul_add,add_add_add_comm,add_add_add_comm T,← add_smul,← add_smul,
    add_comm (conj z),add_comm (conj w),Complex.add_conj,Complex.add_conj]
  module

theorem feed_ev (T A B : Op X) (x y : ℝ) (v : Wave X) :
    (ev v (feed T A B x y)).re = (ev v T).re + x*(ev v A).re + y*(ev v B).re := by
  simp only [feed,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]

theorem price_abs (ht : Base T) (ha : Probe A a) (hb : Probe B b) (x y : ℝ) :
    |price T A B x y| ≤ (a+b)*(|x|+|y|) := by
  have hh (v) (hv : mass v = 1) :
      |x*(ev v A).re + y*(ev v B).re| ≤ (a+b)*(|x|+|y|) := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ha.size v hv) (abs_nonneg x))
      (mul_le_mul_of_nonneg_left (hb.size v hv) (abs_nonneg y))).trans
    linarith only [mul_nonneg ha.nn (abs_nonneg y),mul_nonneg hb.nn (abs_nonneg x)]
  have hu := feed_herm ht ha hb x y
  apply abs_le.mpr
  constructor
  · obtain ⟨v,hv,hz⟩ := ht.zero
    refine le_trans ?_ ((peak_spec hu).1 _ hv)
    rw [feed_ev,hz,zero_add]
    exact (abs_le.mp (hh v hv)).1
  apply peak_le hu
  intro v hv
  rw [feed_ev,add_assoc]
  exact (add_le_of_nonpos_left (ht.nonpos hv)).trans (abs_le.mp (hh v hv)).2

end XY.Square.Pin
