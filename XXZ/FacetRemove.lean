module

public import XXZ.FacetConditional

/-!
# Removing the auxiliary colors in the spin chessboard estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

theorem weighted (ho : 2 ∣ L+3) (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (F : Film L N → ℝ) (hf : ∀ v, 0 ≤ F v) :
    ∑ u : Story L N, Crown.weight t K β u *
      uniform (fun f => F (paint ho (color u f))) ≤ ∑ v, cycle t K β v * F v := by
  have he (u : Story L N) : Crown.weight t K β u * uniform (fun f => F (paint ho (color u f))) =
      ∑ v, (if Compatible u v then Crown.price t K β u else 0) * F v := by
    have hc : (Fintype.card (Component u → Bool):ℝ) = 2^pieces u := by
      simp [pieces,Nat.card_eq_fintype_card]
    rw [uniform,Crown.weight,hc,mul_assoc,mul_div_cancel₀ _ (by positivity),
      colored_sum ho u F,Finset.mul_sum]
    simp only [mul_ite,ite_mul,zero_mul,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (proto_le ht hk hp v) (hf v)

namespace Layout

variable (p : Layout L N)

def assignment (u : Story L N) (i : p.Blocks) (j : p.Inner) :=
  node u (p.pos i j).1 (p.pos i j).2

def frequent (r : ℝ) (T : (p.Inner → Bool) → Prop) (i : p.Blocks) (u : Story L N) :=
  r ≤ share (fun f : Component u → Bool => T (f ∘ p.assignment u i))

theorem view_eq (u : Story L N) (f : Component u → Bool) (i : p.Blocks) :
    p.view i (paint p.parity (color u f)) = f ∘ p.assignment u i := by
  funext j
  simp only [view,paint,Equiv.coe_fn_mk,dye_dye]
  rfl

theorem remove {s : ℝ} (T : (p.Inner → Bool) → Prop) (hT : p.Symmetric T)
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hs : 0 ≤ s)
    (hall : event (cycle t K β) (fun v => ∀ i, p.hit T i v) ≤
      Crown.moment t K 0 (N*β) L * Real.exp (-(s*Fintype.card p.Blocks))) (r : ℝ) :
    Rare (Crown.weight t K β) (Crown.moment t K 0 (N*β) L) (s*r - Real.log 2) (p.frequent r T) := by
  have he : Rare (cycle t K β) (Crown.moment t K 0 (N*β) L) s (p.hit T) :=
    p.joint T hT ht hk hb.le hall
  have h := he.condition (Crown.moment_pos ..).le hs
    (fun u : Story L N => (Crown.weight_pos ht hk hb u).le)
    (fun u f => paint p.parity (color u f)) (weighted p.parity ht hk hb.le) r
  simp only [hit,view_eq] at h
  exact h

end Layout

end XY.Square.Facet
