module

public import XXZ.WhirlCost
public import XXZ.PassOptical

/-!
# Bond strain for a nonconstant horizontal vector potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def cost (ψ : Wave (Site L)) (f : SwapTail.Test (Site L)) (a : ℝ) (i : Edge L) :=
  ∑ σ, ‖ψ σ‖ * ‖ψ (stepAt i σ)‖ * (a*Pass.drive i σ + f σ - f (stepAt i σ))^2

theorem cost_nn (ψ : Wave (Site L)) (g : SwapTail.Test (Site L)) (a : ℝ) (i : Edge L) :
    0 ≤ cost ψ g a i := sum_nonneg fun _ _ => by positivity

theorem perm_mean (hu : mass u = 1) (e : Perm X) : ∑ σ, ‖u σ‖ * ‖u (e σ)‖ ≤ 1 := by
  apply le_trans (b:=∑ σ, (‖u σ‖^2+‖u (e σ)‖^2)/2)
  · exact sum_le_sum fun σ _ => by nlinarith [sq_nonneg (‖u σ‖ - ‖u (e σ)‖)]
  rw [← sum_div,sum_add_distrib,Equiv.sum_comp e (fun σ => ‖u σ‖^2)]
  change (mass u + mass u)/2 ≤ _
  rw [hu]; norm_num

theorem debit_close (hu : mass ψ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {V : Site L → ℝ} (hv : ∀ σ,
      |Pass.moment V (stepAt i σ) - Pass.moment V σ - c*Pass.drive i σ| ≤ b)
    (hc : cost ψ g c i ≤ a^2) :
    debit ψ (g - Pass.moment V) (stepAt i) ≤ (2*(a+b))^2 := by
  have hh := mul_le_mul_of_nonneg_left (perm_mean hu (stepAt i)) (sq_nonneg b)
  apply le_trans (b:=2*(cost ψ g c i + b^2*(∑ σ, ‖ψ σ‖ * ‖ψ (stepAt i σ)‖)))
  · rw [cost,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro σ _
    simp only [Pi.sub_apply]
    rw [mul_comm (b^2),← mul_add,mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := sq_le_sq.mpr ((hv σ).trans (le_abs_self b))
    linarith only [he,sq_nonneg ((c*Pass.drive i σ + g σ - g (stepAt i σ)) -
      (Pass.moment V (stepAt i σ) - Pass.moment V σ - c*Pass.drive i σ))]
  linarith only [hc,hh,sq_nonneg a,sq_nonneg b,mul_nonneg ha hb]

end XY.Square.Rill
