module

public import XXZ.FaintArc

/-!
# Multiplying the configuration phases costs at most the square of the multiplier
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

open Switch

theorem charge_id (t K μ : ℝ) (v : Wave X) (f : Bool ↪ X) :
    amount t K μ (pureMoments (modulus v)) f - amount t K μ (pureMoments v) f =
      t * ∑ σ, (‖v σ‖*‖v (Switch.swap f σ)‖ - (conj (v σ) * v (Switch.swap f σ)).re) := by
  have hh := Switch.score_eq (rep_pure (modulus v)) t K μ f
  have he := Switch.score_eq (rep_pure v) t K μ f
  have hp : Diag.prob (pureMoments (modulus v)) = Diag.prob (pureMoments v) := by
    ext σ
    simp [Diag.prob_pure,modulus]
  rw [hp] at hh
  rw [sum_sub_distrib]
  simp only [Switch.align,Diag.entry_pure,modulus,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.ofReal_re] at he hh
  linarith only [he,hh]

theorem charge_le (ht : 0 ≤ t) (K μ : ℝ) (v : Wave X) (f : Bool ↪ X) (n : ℕ) :
    amount t K μ (pureMoments (modulus v)) f - amount t K μ (pureMoments (amplify v n)) f ≤
      (n:ℝ)^2 * (amount t K μ (pureMoments (modulus v)) f - amount t K μ (pureMoments v) f) := by
  have hh := charge_id t K μ (amplify v n) f
  simp only [amp_mod,amp_norm] at hh
  rw [hh,charge_id,mul_left_comm _ t,mul_sum (a:=(n:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => cost_product v n σ _) ht

theorem amplified_cost (ht : 0 ≤ p.1) (u : Wave (Site L)) (n : ℕ) :
    cost p (amplify u n) ≤ (1+(n:ℝ)^2)*cost p u := by
  have he := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun b _ =>
    charge_le ht p.2.1 p.2.2 u (edge L x b) n
  simp only [sum_sub_distrib,← mul_sum,amount_sum,total_pure] at he
  have hu := cost_mod ht u
  have hv := mul_nonneg (sq_nonneg (n:ℝ)) (cost_nn p (modulus u))
  rw [cost_eq,cost_eq,amp_mass]
  rw [cost_eq,cost_eq,mass_modulus] at hu
  rw [cost_eq,mass_modulus] at hv
  linarith only [he,hu,hv]

end XY.Square.Faint
