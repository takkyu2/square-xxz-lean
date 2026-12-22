module

public import XXZ.DrivePeak

/-!
# Fixed-square measurements after the volume limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def measure (l : Road (𝒰 : Filter ι) p) (R : ℕ) (α : Vecs l) :=
  limUnder (𝒰 : Filter ι) (fun i => length l R i (α i))

theorem measure_limit (h : UnitSoft l α) (R : ℕ) :
    Tendsto (fun i => length l R i (α i)) 𝒰 (𝓝 (measure l R α)) := by
  apply bounded_limit (a:=4)
  filter_upwards [h.2] with i hi
  rw [length,size_quad,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (Kick.val_abs ..) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [hi,mul_one]
  linarith only [quad_norm (l.L i) R]

theorem measure_bounds (h : UnitSoft l α) (R : ℕ) :
    0 ≤ measure l R α ∧ measure l R α ≤ 4 := by
  constructor
  · exact ge_of_tendsto (measure_limit h R) (Eventually.of_forall fun _ =>
      add_nonneg (mass_nonneg _) (mass_nonneg _))
  apply le_of_tendsto (measure_limit h R)
  filter_upwards [h.2] with i hi
  rw [length,size_quad]
  have he := Pulse.val_norm (α i) (quad (wide (l.L i) R false))
  rw [hi,mul_one] at he
  linarith only [he,quad_norm (l.L i) R]

theorem score_value (h : UnitSoft l α) (R : ℕ) (a : ℝ) :
    value l (score l R a 2) α = a*value l (wField l) α - measure l R α := by
  apply Tendsto.limUnder_eq
  refine (((value_limit (w_bound l) h.1.small).const_mul a).sub (measure_limit h R)).congr fun i => ?_
  rw [score_val,div_self (two_ne_zero (α:=ℝ)),one_mul]
  rfl

theorem mean_fixed (h : UnitSoft l α) (ht : 0 < p.1) (hp : Suitable p) (R : ℕ) :
    Tendsto (fun i => Pulse.val (α i) (ay (wide (l.L i) R false))) 𝒰
      (𝓝 (value l (wField l) α)) := by
  have he : Tendsto (fun i => Pulse.val (α i) (ay (wide (l.L i) R false)) -
      Pulse.val (α i) (W 0)) 𝒰 (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.2,Band.fixed l ht hp h.1.zero R (show 0 < ε/4 by positivity)] with i hi hj
    rw [Real.dist_eq,sub_zero]
    exact (delta_w _ _ _).trans_lt (by linarith only [hj _ hi le_rfl,hε])
  simpa only [wField,sub_add_cancel,zero_add] using he.add (value_limit (w_bound l) h.1.small)

theorem measure_floor (h : UnitSoft l α) (ht : 0 < p.1) (hp : Suitable p) (R : ℕ) :
    value l (wField l) α ^ 2 ≤ measure l R α := by
  apply le_of_tendsto_of_tendsto ((mean_fixed h ht hp R).pow 2) (measure_limit h R)
  filter_upwards [h.2] with i hi
  exact (val_square_le hi _).trans (le_add_of_nonneg_left (mass_nonneg _))

end XY.Square.Drive
