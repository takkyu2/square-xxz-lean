module

public import XXZ.SourcesTrial

/-!
# The common tilt sum rule at every strictly positive profile
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}
variable {d : Regime U p} {o : Faint.Pts d.road} {J : Marks d κ} {b : Bool}
  {f g : ℂ → ℂ} {r₀ : Cell}

theorem stretch_le (h : x^2+y^2 ≤ 1) (t : ℝ) : x+t*y ≤ stretch t := by
  apply le_of_sq_le_sq _ (stretch_pos _).le
  rw [stretch_sq]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),sq_nonneg (y-t*x),h]

theorem stretch_exact (h : x^2+y^2 ≤ 1) (he : stretch t ≤ x+t*y) :
    x + t*y = stretch t ∧ y = t*x := by
  have he := le_antisymm (stretch_le h t) he
  have he' := congrArg (fun a : ℝ => a^2) he
  rw [stretch_sq] at he'
  refine ⟨he,?_⟩
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (by linarith only [he',h,mul_le_mul_of_nonneg_left h (sq_nonneg t)]) (sq_nonneg _)

theorem Prepared.aligned (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (t : ℝ) (i : κ) :
    longitudinal d J X (t • X) i + t * transverse d J X (t • X) i = stretch t ∧
    transverse d J X (t • X) i = t * longitudinal d J X (t • X) i := by
  let a := longitudinal d J X (t • X)
  let b := transverse d J X (t • X)
  let D := fun j => stretch t * X j - (X j*a j + (t • X) j * b j)
  have hd (j : κ) (_ : j ∈ univ) : 0 ≤ D j := by
    unfold D
    rw [Pi.smul_apply,smul_eq_mul]
    have h₁ : a j + t*b j ≤ stretch t := stretch_le (unit_bound ..) t
    linarith only [mul_le_mul_of_nonneg_left h₁ (hX j).le]
  have hi : D i ≤ 0 := by
    refine (single_le_sum hd (mem_univ i)).trans ?_
    rw [show (∑ j, D j) = stretch t * ∑ j, X j - fee d J X (t • X) X (t • X) by
      rw [mul_sum,fee,← sum_sub_distrib]]
    exact sub_nonpos.mpr ((h.lower J hm hX t).trans (price_upper d J hm _ _))
  apply stretch_exact (unit_bound ..)
  apply le_of_mul_le_mul_left _ (hX i)
  unfold D a b at hi
  rw [Pi.smul_apply,smul_eq_mul] at hi
  linarith only [hi]

theorem Prepared.axis (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (i : κ) : longitudinal d J X 0 i = 1 := by
  simpa only [zero_smul,zero_mul,add_zero,stretch_zero] using (h.aligned J hm hX 0 i).1

theorem Prepared.price (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) : Sources.price d J X 0 = ∑ i, X i := by
  apply le_antisymm
  · exact (price_upper d J hm X 0).trans_eq (by simp [fee,h.axis J hm hX])
  simpa only [zero_smul,stretch_zero,one_mul] using h.lower J hm hX 0

theorem Prepared.ward (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (i : κ) : linear d J hX i X = 1 := by
  have hr := radial_all d J hm hX X i (h.axis J hm hX i)
  apply tendsto_nhds_unique (first d J hm hX X i (h.axis J hm hX i))
  have ht := hr.cont.tendsto
  rw [hr.a] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(h.aligned J hm hX t i).2,mul_div_cancel_left₀ _ (show t ≠ 0 from ht)]

end XY.Square.Sources
