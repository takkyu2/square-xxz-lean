module

public import XXZ.FaintCeiling
public import XXZ.Checkerboard

/-!
# Zero total excess controls windows even when their size varies with the box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem uniform_ceiling (ht : 0 < p.1) (hd : magnetization p ^ 2 / 4 < d) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L R : ℕ, N ≤ R → R ≤ L → ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < s →
        window (inBox L v) (square R) < d := by
  by_contra! h
  let e := fun n : ℕ => (1:ℝ)/(n+1)
  have hp (n) : 0 < e n := by unfold e; positivity
  have hz : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hdist ht' hk L R hr hl v hv hc hw using fun n => h (e n) n (hp n)
  have hu : Tendsto z atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le) hz
  have hr' : Tendsto R atTop atTop := tendsto_atTop_mono hr tendsto_id
  let l : Road atTop p := ⟨L,z,tendsto_atTop_mono hl hr',hu,Eventually.of_forall fun i =>
    ⟨ht' i,hk i⟩⟩
  have ha : Scope l R := ⟨hr',Eventually.of_forall hl⟩
  have hs : Soft l v := by
    refine ⟨⟨1,Eventually.of_forall fun i => (hv i).le⟩,
      squeeze_zero (fun i => cost_nn ..) (fun i => ?_) hz⟩
    rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add]
    exact (hc i).le
  have hg : (half p)^2 < d := by rwa [half,div_pow,show (2:ℝ)^2=4 by norm_num]
  obtain ⟨i,hi⟩ := (ha.ceiling hs (Eventually.of_forall hv) ht hg).exists
  rw [avg,Pin.Net.wide_value,← square_eq] at hi
  exact hi.not_ge (hw i)

end XY.Square.Faint
