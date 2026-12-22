module

public import XXZ.BandSlowView
public import XXZ.BandLeak

/-!
# Continuation forces the high-energy part of the real average to vanish
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def tx (l : Road (𝒰 : Filter ι) p) (N : ι → ℕ) : Ops l := fun i => ax (avg l N i)

def peakTrial (d : Clock l) (α : Vecs l) := Trial d α ∧
  Tendsto (fun i => Pulse.val (α i) (W 0)) (𝒰 : Filter ι) (𝓝 (magnetization p))

theorem upper {u w e M : ℝ} (hm : 0 ≤ M) (hx : 2*M < a) (he : 0 < e)
    (hl : 0 ≤ b) (h : b + w^2 ≤ M^2 + min e (e^2)) (hw : w-u ≥ -e) :
    a*u + b ≤ a*M+(2*a+1)*e := by
  have hh : w ≤ M+e := by
    by_contra! ht
    nlinarith only [hl,h,min_le_right e (e^2),pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0),
      mul_nonneg hm he.le]
  nlinarith only [h,min_le_left e (e^2),sq_nonneg (M-w),mul_nonneg hm he.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx.le),
    mul_le_mul_of_nonneg_left (show u ≤ w+e by linarith) (by linarith : 0 ≤ a)]

theorem ceiling (ht : 0 < p.1) (hn : View d N) (ha : 2*magnetization p < a)
    (h : Flat d α) (he : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι),
      a*Pulse.val (α i) (W 0) + leak d (tx l N) i (α i) ≤ a*magnetization p + ε := by
  have hm : 0 ≤ magnetization p := M_nonneg ..
  have ha' : 0 < 2*a+1 := by linarith
  let e := ε/(2*a+1)
  have hp : 0 < e := div_pos he ha'
  filter_upwards [caps (mild_flat h) h.unit hn.toScope ht
    (show 0 < min e (e^2) by positivity),h.unit,
    (hn.track h).eventually (le_mem_nhds (neg_lt_zero.mpr hp))] with i hi hj hk
  rw [show ε = (2*a+1)*e by unfold e; field_simp]
  apply upper hm ha hp (leak_nn ..) _ hk
  exact le_trans (add_le_add (leak_le d (tx l N) i (α i)) (val_square_le hj _)) hi

theorem high_zero (ht : 0 < p.1) (hn : View d N) (h : Trial d α)
    (hb : peakTrial d β) :
    Tendsto (fun i => leak d (tx l N) i (α i)) (𝒰 : Filter ι) (𝓝 0) := by
  have hc : Code d (leak d (tx l N)) :=
    leak_code d ⟨2*1,Eventually.of_forall fun _ => ax_norm (wide_norm ..)⟩
      (fun _ => ax_h _) (fun _ => active_avg _ _)
  have hi (x) (hx : 2*magnetization p < x) (v) (hv : Flat d v) (ε) (he : 0 < ε) :=
    ceiling ht hn hx hv he
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hu : ∀ᶠ i in (𝒰 : Filter ι), leak d (tx l N) i (α i) ≤ 0+ε/2 := by
    apply hc.cut (fun _ => 0) (a:=magnetization p) (C:=2*magnetization p) _ _ h (half_pos he)
    · simpa only [add_zero,spot] using hi
    intro x _ δ hd
    refine ⟨β,hb.1,?_⟩
    filter_upwards [(hb.2.const_mul x).eventually (le_mem_nhds
      (show x*magnetization p - δ < x*magnetization p by linarith))] with i hj
    simp only [spot]
    linarith only [hj,leak_nn d (tx l N) i (β i)]
  filter_upwards [hu] with i hi
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (leak_nn ..)]
  linarith

end XY.Square.Band
