module

public import XXZ.SourcesMarks

/-!
# Coherently rotated near-optimal vectors yield a lower supporting value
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

theorem turned_value (P : κ → Site L) (X : κ → ℝ) (t : ℝ) (ψ : Wave (Site L)) :
    (ev (orient t ψ) (profile P X (t • X) 1)).re =
      ∑ i, stretch t * X i * (2*(ev ψ (ladder (P i) false)).re) := by
  simp only [profile,ev_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh : ladder (P i) true = (ladder (P i) false)ᴴ := (ladder_adj (P i) false).symm
  simp only [localField,pauliX,W,hh,ev_add,ev_smul,ev_sub,ev_adjoint,orient_ladder,
    Pi.smul_apply,smul_eq_mul,mul_one,Complex.add_re,Complex.re_ofReal_mul,Complex.I_mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_im]
  linear_combination 2 * X i * direction_identity t (ev ψ (ladder (P i) false))

theorem trial_bound (h : Meets p q s ε P) (hs : 0 < s)
    (hX : Interior X) (t : ℝ) :
    stretch t * (∑ i, X i) * (magnetization p - ε) - (ε+2*s) ≤ score q s P X (t • X) := by
  obtain ⟨ψ,hv,he,ha⟩ := h
  have hm := (orient_mass t ψ).trans hv
  have hl : stretch t * (∑ i, X i) * (magnetization p - ε) ≤
      (ev (orient t ψ) (profile P X (t • X) 1)).re := by
    rw [turned_value,mul_sum,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i).le
      (mul_pos (stretch_pos t) (hX i)).le
  have hb : -2 ≤ (ev (orient t ψ) (background L)).re := by
    have hh := val_bound (orient t ψ) (background L)
    rw [hm,mul_one] at hh
    linarith only [neg_le_abs (ev (orient t ψ) (background L)).re,
      Complex.abs_re_le_norm (ev (orient t ψ) (background L)),hh,background_norm L]
  rw [score,le_div_iff₀ hs]
  refine le_trans ?_ ((peak_spec (gen_herm q s P X (t • X))).1 _ hm)
  rw [generator,drive,ev_add,ev_smul,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.add_re,Complex.re_ofReal_mul,gen_ev q hm,orient_energy]
  linarith only [he,mul_le_mul_of_nonneg_left hl hs.le,mul_le_mul_of_nonneg_left hb (sq_nonneg s)]

theorem Prepared.lower (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (t : ℝ) :
    stretch t * (∑ i, X i) ≤ price d J X (t • X) := by
  apply le_of_mul_le_mul_right _ hm
  have he : Tendsto (fun ε : ℝ => stretch t * (∑ i, X i) * (magnetization p - ε) - ε)
      (𝓝[>] 0) (𝓝 (stretch t * (∑ i, X i) * magnetization p)) := by
    simpa using ((show Continuous (fun ε : ℝ =>
      stretch t * (∑ i, X i) * (magnetization p - ε) - ε) by fun_prop).continuousWithinAt
        (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := (tendsto_const_nhds
    (x:=stretch t * (∑ i, X i) * (magnetization p - ε))).sub ((d.zero.const_mul 2).const_add ε)
  rw [mul_zero,add_zero] at hh
  refine le_of_tendsto_of_tendsto hh (price_eq d J X (t • X) hm) ?_
  filter_upwards [h.trial hε J,d.pos] with i hi hs
  exact trial_bound hi hs hX t

end XY.Square.Sources
