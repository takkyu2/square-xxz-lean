module

public import XXZ.SourcesQuadratic

/-!
# Second variation across different positive source profiles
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

def response (d : Regime U p) (J : Marks d κ) (hX : Interior X) (Y : κ → ℝ) :=
  fun i => linear d J hX i Y

def reward (Z D V : κ → ℝ) := ∑ i, (2*D i*V i - Z i*(V i)^2)

def cost (d : Regime U p) (J : Marks d κ) (hX : Interior X) (Y : κ → ℝ) :=
  form d J hX Y - ∑ i, X i*(response d J hX Y i)^2

theorem Prepared.scaled_fee (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (Y Z D : κ → ℝ) :
    Tendsto (fun t : ℝ => 2*(fee d J X (t • Y) Z (t • D) - ∑ i, Z i)/t^2)
      (𝓝[≠] 0) (𝓝 (reward Z D (response d J hX Y))) := by
  simp only [fee,← sum_sub_distrib,Finset.mul_sum,Finset.sum_div,reward,response]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h₁ := (first d J hm hX Y i (h.axis J hm hX i)).const_mul (2*D i)
  have h₂ := (second d J hm hX Y i (h.axis J hm hX i)).const_mul (Z i)
  have hh := h₁.add h₂
  rw [mul_neg,← sub_eq_add_neg] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem Prepared.variation (h : Prepared d) (J : Marks d κ) (hm : 0 < magnetization p)
    (hX : Interior X) (hZ : Interior Z) (Y D : κ → ℝ) :
    reward Z D (response d J hX Y) ≤ form d J hZ D + cost d J hX Y := by
  have hh := le_of_tendsto_of_tendsto (((h.quadratic J hm hX Y).add
    (h.scaled_fee J hm hX Y Z D)).sub (h.scaled_fee J hm hX Y X Y))
      (h.quadratic J hm hZ D) (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [div_eq_mul_inv]
        linarith only [mul_le_mul_of_nonneg_right (support d J hm X (t • Y) Z (t • D))
          (show 0 ≤ 2*(t^2)⁻¹ by positivity)])
  have eq : reward X Y (response d J hX Y) =
      form d J hX Y + cost d J hX Y := by
    rw [reward,cost,form,sum_sub_distrib,← add_sub_assoc,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by unfold response; ring
  linarith only [hh,eq]

end XY.Square.Sources
