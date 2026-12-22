module

public import XXZ.PinQuote

/-!
# Convex radial rates and elementary joint and separate bounds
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

theorem rate_at (ht : Base T) (ha : Probe A a) (hs : 0 < s) :
    ∃ v, mass v = 1 ∧ rate T A s = (ev v T).re / s + (ev v A).re := by
  obtain ⟨v,hv,he⟩ := (peak_spec (ht.herm.add (herm_scaled ha.herm s))).2
  refine ⟨v,hv,?_⟩
  rw [rate,← he,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,add_div,
    mul_div_cancel_left₀ _ hs.ne']

theorem rate_ge (ht : Base T) (ha : Probe A a) (hs : 0 < s) {v} (hv : mass v = 1) :
    (ev v T).re / s + (ev v A).re ≤ rate T A s := by
  have hh := (peak_spec (ht.herm.add (herm_scaled ha.herm s))).1 _ hv
  rw [ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul] at hh
  have hu := div_le_div_of_nonneg_right hh hs.le
  rwa [add_div,mul_div_cancel_left₀ _ hs.ne'] at hu

theorem rate_mem (ht : Base T) (ha : Probe A a) (hs : 0 < s) :
    rate T A s ∈ Set.Icc 0 a := by
  obtain ⟨v,hv,he⟩ := rate_at ht ha hs
  refine ⟨div_nonneg (ht.flat.ge.trans ((ha.scale hs.le).peak ht.herm ht.ready)) hs.le,?_⟩
  rw [he]
  exact (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (ht.nonpos hv) hs.le)).trans
    (abs_le.mp (ha.size v hv)).2

theorem rate_mono (ht : Base T) (ha : Probe A a) : MonotoneOn (rate T A) (Set.Ioi 0) := by
  intro r hr s hs hh
  obtain ⟨v,hv,he⟩ := rate_at ht ha hr
  rw [he]
  refine le_trans (add_le_add ?_ le_rfl) (rate_ge ht ha hs hv)
  rw [div_le_div_iff₀ hr hs]
  exact mul_le_mul_of_nonpos_left hh (ht.nonpos hv)

theorem rate_scale (T A : Op X) (s x : ℝ) (hx : 0 < x) :
    rate T ((x:ℂ) • A) s = x * rate T A (s*x) := by
  rw [rate,rate,smul_smul,← Complex.ofReal_mul]
  field_simp

theorem rate_joint (ht : Base T) (ha : Probe A a) (hb : Probe B b) (hs : 0 < s) :
    rate T A s ≤ rate T (A+B) s := by
  rw [rate,rate,smul_add,← add_assoc]
  exact div_le_div_of_nonneg_right ((hb.scale hs.le).peak (ht.herm.add (herm_scaled ha.herm s))
    (ht.ready.add (ha.scale hs.le).plain)) hs.le

theorem rate_sub (ht : Base T) (ha : Probe A a) (hb : Probe B b) (hs : 0 < s) :
    rate T (A+B) s ≤ rate T A (s*2) + rate T B (s*2) := by
  obtain ⟨v,hv,he⟩ := rate_at ht (ha.add hb) hs
  rw [he,ev_add,Complex.add_re]
  refine le_trans (le_of_eq ?_) (add_le_add (rate_ge ht ha (by positivity) hv)
    (rate_ge ht hb (by positivity) hv))
  field_simp
  ring

end XY.Square.Pin
