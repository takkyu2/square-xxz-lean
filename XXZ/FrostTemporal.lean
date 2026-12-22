module

public import XXZ.FrostPair

/-!
# Temporal field cost from the symmetrized hopping on individual edges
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

theorem base_energy (t K : ℝ) (hv : mass ψ = 1) :
    (ev ψ (Crown.evolution t K L)).re ≤ top t K L := by
  rw [Crown.evolution_eq,ev_neg,Complex.neg_re,top]
  have he := box_min_energy t K (2*K) hv
  unfold energy at he
  linarith

theorem conjugate_diag (f : Field X) (g : Config X → ℂ) :
    conjugate f (diagonal g) = diagonal g := by
  have he : gauge f * diagonal g = diagonal g * gauge f := by
    rw [gauge,diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)
  rw [conjugate,he,mul_assoc,gauge_inv,mul_one]

theorem expanded (t K : ℝ) (L : ℕ) :
    Crown.evolution t K L = -diagonal (fun σ : Config (Site L) =>
        ((K * ∑ e, double σ e - 2*K * countBits σ : ℝ):ℂ)) +
      (t:ℂ) • ∑ e : Edge L, Walls.rotate e := by
  rw [Crown.evolution_eq,full_eq,neg_sub,sub_eq_neg_add]

theorem temporal (ht : 0 ≤ t) (K : ℝ) (b : Edge L → ℝ) (hb : ∀ e, b e ≤ 1)
    (hf : ∀ e σ, e ∉ walls σ → |f σ - f (switch e σ)| ≤ b e) :
    Cap t K 0 f (t * ∑ e, (b e)^2) := by
  intro v hv
  have he := base_energy t K hv
  have hg : (ev v (conjugate f (Crown.evolution t K L))).re ≤
      (ev v (Crown.evolution t K L)).re + t * ∑ e, (b e)^2 := by
    rw [expanded]
    have hd (D A : Op (Site L)) :
        conjugate f (-D + (t:ℂ) • A) =
          -conjugate f D + (t:ℂ) • conjugate f A := by
      simp only [conjugate,mul_add,add_mul,mul_neg,neg_mul,Matrix.smul_mul,Matrix.mul_smul]
    rw [hd,conjugate_diag]
    simp only [conjugate,Matrix.mul_sum,Matrix.sum_mul,ev_add,ev_smul,ev_sum,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_sum,add_assoc,← mul_add,← sum_add_distrib]
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ =>
      rotate_cap e (hf e) (hb e) hv) ht
  simp only [drift,show diag (0:Field (Site L)) = 0 by simp [diag],zero_add]
  linarith

end XY.Square.Frost
