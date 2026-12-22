module

public import XXZ.PrismBits

/-!
# Reality of binary strings and the vanishing skew part
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

def Clear {X : Type} (A : Op X) := ∀ i j, conj (A i j) = A i j

theorem Clear.mul {X : Type} [Fintype X] {A B : Op X} (ha : Clear A) (hb : Clear B) :
    Clear (A*B) := by
  intro i j
  simp only [Matrix.mul_apply,map_sum,map_mul,ha _ _,hb _ _]

theorem clear_one (L : ℕ) : Clear (1 : Op (Site L)) := by
  intro i j
  simp [Matrix.one_apply]

theorem clear_ribbon (w p n a x) (ha : a ≠ Dye.y) :
    Clear (ribbon w p n a x) := by
  induction n with
  | zero => exact clear_one _
  | succ n ih =>
    rw [ribbon_next]
    apply Clear.mul _ ih
    cases Nat.testBit x n
    · exact clear_one _
    intro i j
    cases a
    · simp [tooth,ink,Dots.spin,sx,ladder,apply_ite (starRingEnd ℂ)]
    · contradiction
    simp [tooth,ink,Dots.spin,sz,hop,Matrix.mul_apply,ladder,apply_ite (starRingEnd ℂ)]

theorem real_ev (w : World) {A : Op (Site w.L)} (ha : Clear A) :
    conj (ev w.ψ A) = ev w.ψ A := by
  rw [Poles.unique w.hl w.ht w.hk (w.hg.modulus w.ht) w.hg A]
  simp only [ev,XY.modulus,map_sum,map_mul,Complex.conj_ofReal,mulVec,dotProduct,ha _ _]

def measured (w p u) := (ev w.ψ (string w p u)).re

theorem measure_complex (w p u) : (measured w p u:ℂ) = ev w.ψ (string w p u) := by
  have h := congrArg Complex.im (real_ev w
    ((clear_ribbon w p 1024 .x (Prod.fst u) (by decide)).mul
      (clear_ribbon w p 1024 .z (Prod.snd u) (by decide))))
  change (conj (ev w.ψ (string w p u))).im = (ev w.ψ (string w p u)).im at h
  rw [Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact (eq_zero_of_neg_eq h).symm)

theorem skew_ev (hp : Function.Injective p) {u : Mask} (ha : twistSign u u = -1) :
    ∀ᶠ w in large, measured w p u = 0 := by
  filter_upwards [adj hp u] with w hw
  have h := congrArg Complex.re (ev_adjoint w.ψ (string w p u))
  rw [hw,ha,Int.cast_neg,Int.cast_one,neg_one_smul,ev_neg,Complex.neg_re,Complex.conj_re] at h
  exact eq_zero_of_neg_eq h

theorem measured_bound (w p u) : |measured w p u| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm w p u)

end XY.Square.Dots.Prism
