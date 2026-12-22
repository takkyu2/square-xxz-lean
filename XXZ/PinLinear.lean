module

public import XXZ.PinSpeed

/-!
# Additivity of the zero-total-excess support on transverse probes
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
variable {ι : Type*} {U : Ultrafilter ι} {Y : ι → Type} [∀ i, Fintype (Y i)]
  {H P Q : (i : ι) → Op (Y i)}

def pairSpeed (U : Ultrafilter ι) (H P Q : (i : ι) → Op (Y i)) (x : ℝ) :=
  speed U H (fun i => direction (P i) (Q i) x)

theorem Whole.fan (hh : Whole U H) (hp : Tests U P a) (hq : Tests U Q b) :
    ∃ G n, Fan (stages U) G n Prod.fst (a+b) (pairSpeed U H P Q) := by
  choose! G n hG using fun (i : ℝ × ι) (hi : Base (H i.2)) (hu : Probe (P i.2) a)
    (hv : Probe (Q i.2) b) (hs : 0 < i.1) => realize hi hu hv hs
  have he := ((stage_late U).eventually (hh.and (hp.and hq))).and
    ((stage_small U).eventually self_mem_nhdsWithin)
  have hy := he.mono fun i hi => hG i hi.1.1 hi.1.2.1 hi.1.2.2 hi.2
  refine ⟨G,n,hy.mono fun _ hi => hi.1,(stage_small U).mono_right nhdsWithin_le_nhds,?_⟩
  intro x d hx hd R hr
  apply (hh.order (hp.dir hq hx)).approx hd hr
  filter_upwards [hy,hr] with i hi hu
  exact hi.2 _ (hd.trans_le hu.1) x

theorem Whole.first (hh : Whole U H) (hp : Tests U P a) (hq : Tests U Q b)
    (hx : 0 < x) : speed U H P * x ≤ pairSpeed U H P Q x := by
  rw [mul_comm]
  apply le_of_tendsto_of_tendsto (((hh.order hp).tend_const hx).const_mul x) (hh.tend (hp.dir hq hx))
  filter_upwards [(stage_late U).eventually (hh.and (hp.and hq)),
    (stage_small U).eventually self_mem_nhdsWithin] with i hi hs
  exact le_trans (rate_scale _ _ _ x hx).ge (rate_joint hi.1 (hi.2.1.scale hx.le)
    (hi.2.2.scale (inv_pos.mpr hx).le) hs)

theorem Whole.second (hh : Whole U H) (hp : Tests U P a) (hq : Tests U Q b)
    (hx : 0 < x) : speed U H Q / x ≤ pairSpeed U H P Q x := by
  rw [div_eq_mul_inv]
  have he : pairSpeed U H Q P x⁻¹ = pairSpeed U H P Q x := by
    unfold pairSpeed
    congr 1
    funext i
    simp only [direction,Complex.ofReal_inv,inv_inv,add_comm]
  exact (hh.first hq hp (inv_pos.mpr hx)).trans_eq he

theorem Whole.linear (hh : Whole U H) (hp : Tests U P a) (hq : Tests U Q b) :
    speed U H (P + Q) = speed U H P + speed U H Q := by
  refine le_antisymm (hh.subadd hp hq) ?_
  obtain ⟨G,n,h⟩ := hh.fan hp hq
  have hl := h.add (fun _ hx => hh.first hp hq hx) (fun _ hx => hh.second hp hq hx)
  simp only [pairSpeed,dir_one] at hl
  exact hl

end XY.Square.Pin
