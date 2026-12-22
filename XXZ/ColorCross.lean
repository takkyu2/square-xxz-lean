module

public import XXZ.ColorSignal

/-!
# Combining the tests with positive weights or selecting either endpoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

def Signal.cross (S T : Signal) (u v : ℤ) : Signal :=
  ⟨u*S.offset+v*T.offset,u*S.energy+v*T.energy,u*S.recip+v*T.recip,
   u*S.fee+v*T.fee,fun i j => u*S.cells i j + v*T.cells i j⟩

theorem cash_cross (D w K) :
    money D w (S.cross T u v).cells K =
      (u:ℝ)*money D w S.cells K + v*money D w T.cells K := by
  rw [money,money,money,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  congr 1
  rw [polynomial,polynomial,polynomial,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Signal.cross,Int.cast_add,Int.cast_mul]
  ring

theorem Backed.cross (h : Backed D q S) (g : Backed D q T) (hu : 0 < u) (hv : 0 < v) :
    Backed D q (S.cross T u v) := by
  intro K hk hl hr hq
  obtain ⟨r,hr',ha⟩ := h hk hl hr hq
  obtain ⟨s,hs,hb⟩ := g hk hl hr hq
  have u' : (0:ℝ) < u := by exact_mod_cast hu
  have v' : (0:ℝ) < v := by exact_mod_cast hv
  refine ⟨u*r+v*s,by positivity,?_⟩
  apply ((ha.mul u'.le).add (hb.mul v'.le)).replace
  filter_upwards with w _ _
  rw [Signal.value,cash_cross]
  simp only [Signal.cross,Signal.value,Int.cast_add,Int.cast_mul]
  exact le_of_eq (by ring)

theorem Backed.interpolate (h : Backed D q S) (g : Backed D q T) (hk : 0 < K)
    (hl : 1/3 ≤ K) (hu : K ≤ 2) (hq : mainAxis q (1/2) K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1)
    (hb : ∀ᶠ w in large, w.t = 1/2 → w.K = K → 0 ≤ x*S.value D w K + y*T.value D w K) :
    Detected (1/2) K (mainWeight q) (1/2000) := by
  obtain ⟨r,hr,ha⟩ := h hk hl hu hq
  obtain ⟨s,hs,hc⟩ := g hk hl hu hq
  have hr' : 0 < x*r+y*s := by
    rcases hx.eq_or_lt with h'|h'
    · rw [← h',zero_add] at he
      rwa [← h',zero_mul,zero_add,he,one_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos h' hr) (mul_nonneg hy hs.le)
  apply ((ha.mul hx).add (hc.mul hy)).detect_strict hr'
  filter_upwards [hb] with w hw ht hw'
  linarith only [hw ht hw']

end XY.Square.Dots.Prism
