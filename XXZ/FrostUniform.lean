module

public import XXZ.FrostSpatial

/-!
# Uniform bounds for finite families of diagonal fields at fixed total inverse temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

variable {I : Type} [Finite I]

def law (t K β : ℝ) (n : ℕ) [NeZero n] := Facet.cycle t K (dt n * β) (L:=L) (m:=n)

theorem time_total (β : ℝ) (n : ℕ) [NeZero n] : n * (dt n * β) = β := by
  rw [← mul_assoc,dt,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n),one_mul]

theorem dtpos (hb : 0 < β) (n : ℕ) [NeZero n] : 0 < dt n * β :=
  mul_pos (inv_pos.mpr (by exact_mod_cast NeZero.pos n)) hb

theorem zero_sum (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (L n : ℕ) [NeZero n] :
    ∑ v : Crown.Film L n, law t K β n v = Crown.moment t K 0 β L := by
  rw [law,Facet.cycle_sum ht hk (dtpos hb n).le,time_total]

theorem joint (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (he : 0 < ε)
    (V : I → Field (Site L)) (b : I → ℝ) (hc : ∀ i, Cap t K (V i) 0 (b i)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (u : Fin n → I),
      ∑ v, law t K β n v * Real.exp (dt n * β * ∑ i, V (u i) (v i)) ≤
      Crown.moment t K 0 β L *
        Real.exp (volume L + (dt n * β * ∑ i, b (u i)) + β*ε) := by
  filter_upwards [eventually_all.mpr (fun i => (hc i).growth hb he)] with n hn
  intro _ u
  have h := tilted_sum ht hk (dtpos hb n) (fun i => V (u i)) 0 (fun i => b (u i)+ε)
    (fun i => by rw [← add_assoc]; exact hn (u i))
  have heq : dt n * β * ∑ i, (b (u i)+ε) =
      dt n * β * ∑ i, b (u i) + β*ε := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
      mul_left_comm (dt n*β) (n:ℝ),← mul_assoc,time_total]
  rw [heq,time_total,← add_assoc] at h
  simpa only [law,amount,Pi.zero_apply,sub_zero,add_zero,← Finset.mul_sum] using h

end XY.Square.Frost
