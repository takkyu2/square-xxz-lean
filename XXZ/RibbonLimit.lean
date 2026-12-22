module

public import XXZ.RibbonDomain
public import XXZ.Normal

/-!
# Taking limits of strip extensions with a common real majorant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}

theorem lift_limit [l.NeBot] (hs : IsOpen S) {A : ι → ℂ → ℂ}
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (A i) S)
    {B : ℝ → ℝ} (hb : Continuous B) (hu : ∀ᶠ i in l, ∀ z ∈ S, ‖A i z‖ ≤ B z.re)
    (he : ∀ x : ℝ, (x:ℂ) ∈ S → Tendsto (fun i => A i x) l (𝓝 (Real.exp (2*f x) : ℂ)))
    (hp : ∀ z ∈ S, ∀ b : ℝ, Real.exp (2*f z.re) < b → ∀ᶠ i in l, ‖A i z‖ ≤ b) :
    Lift S f := by
  have hm : BoundedNear l A S := by
    intro z hz
    have ht : ContinuousAt (fun w : ℂ => B w.re) z := (hb.comp Complex.continuous_re).continuousAt
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hz)
      (ht (gt_mem_nhds (lt_add_one (B z.re)))))
    exact ⟨r,hr,fun _ hw => (h hw).1,B z.re+1,hu.mono fun _ hi w hw =>
      (hi w (h hw).1).trans (le_of_lt (h hw).2)⟩
  obtain ⟨U,F,hl,hF,ht⟩ := normal hs hm hd
  refine ⟨F,hF,?_,fun x hx => tendsto_nhds_unique (ht x hx) ((he x hx).mono_left hl)⟩
  intro z hz
  exact le_of_not_gt fun hgt => by
    obtain ⟨b,hb',hlb⟩ := exists_between hgt
    exact hlb.not_ge (le_of_tendsto (ht _ hz).norm ((hp _ hz _ hb').filter_mono hl))

theorem lift_closed [l.NeBot] (hs : IsOpen S) {A : ι → ℝ → ℝ}
    (hd : ∀ᶠ i in l, Lift S (A i))
    {B : ℝ → ℝ} (hb : Continuous B) (hu : ∀ᶠ i in l, ∀ x : ℝ, A i x ≤ B x)
    (ht : ∀ x, Tendsto (fun i => A i x) l (𝓝 (f x))) : Lift S f := by
  have hh (i) : ∃ G : ℂ → ℂ, Lift S (A i) → DifferentiableOn ℂ G S ∧
      (∀ z ∈ S, ‖G z‖ ≤ Real.exp (2*A i z.re)) ∧
      ∀ x : ℝ, (x:ℂ) ∈ S → G x = (Real.exp (2*A i x) : ℂ) := by
    by_cases h : Lift S (A i)
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨0,fun hf => (h hf).elim⟩
  choose G hG using hh
  have hl (x) := ((ht x).const_mul (2:ℝ)).rexp
  refine lift_limit (A:=G) hs (hd.mono fun i hi => (hG i hi).1)
    (B:=fun x => Real.exp (2*B x)) (by fun_prop) ?_ ?_ ?_
  · filter_upwards [hd,hu] with i hi hh z hz
    exact ((hG i hi).2.1 z hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))
  · intro x hx
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (hl x)).congr' ?_
    filter_upwards [hd] with i hi
    exact ((hG i hi).2.2 x hx).symm
  intro z hz b h
  filter_upwards [hd,(hl z.re).eventually (gt_mem_nhds h)] with i hi hh
  exact ((hG i hi).2.1 z hz).trans (le_of_lt hh)

end XY.Square.Ribbon
