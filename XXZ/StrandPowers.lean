module

public import XXZ.StrandField

/-!
# Uniform simultaneous directed transfers on arbitrary low-density samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def fine (q : Parameters) (r s : ℝ) (N : ℕ) (m : ℝ) :=
  4096*(N+4:ℝ)^2*Cloud.fee q ≤ s^16*r^4*m

theorem enough (hr : 0 < r) (hu : r ≤ 1) (hs : 0 < s) (hv : s ≤ 1)
    (hf : fine q r s N (pop J)) :
    4*(N+4:ℝ)^2*(2*(4/pop J)) ≤ r ∧
    (32/s^16)*(48*(N+4:ℝ)^2*(2*(4/pop J))*(2*(16*magnitude q.1 q.2.1 q.2.2))) ≤ r^4/2 := by
  have h₁ := pop_pos J
  have h₂ : 1 ≤ Cloud.fee q := by
    unfold Cloud.fee magnitude
    linarith [abs_nonneg q.1,abs_nonneg q.2.1,abs_nonneg q.2.2]
  have h₃ : s^16*r^4 ≤ r := by
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.le hv)).trans
      (pow_le_of_le_one hr.le hu (by decide))
  unfold fine at hf
  constructor
  · have h₄ := ((le_mul_of_one_le_right (by positivity) h₂).trans hf).trans
      (mul_le_mul_of_nonneg_right h₃ h₁.le)
    field_simp
    nlinarith only [h₄,sq_nonneg (N+4:ℝ)]
  unfold Cloud.fee at hf
  field_simp
  linarith only [hf]

theorem powers (hp : Panel p q L R s ε) (hf : Sampled q R s f₁) (hg : Sampled q R s f₂)
    (ht : FieldGround q.1 q.2.1 q.2.2 h E L ψ) (he : 2400*ε ≤ r^2)
    (hh : 4*|h| * ‖XY.transverse (Site L)‖ ≤ s^16) (hh' : |h| ≤ 1)
    (hr : 0 < r) (hu : r ≤ 1)
    (h₁ : fine q r s N (pop J)) (h₂ : fine q r s N (pop Y)) (hn : n ≤ N) :
    len ((Cloud.defect (Cloud.level p) (Cloud.sample f₁ false) (Cloud.sample f₂ false))^n *ᵥ ψ)
      ≤ r^n := by
  let δ := max (4/pop J) (4/pop Y)
  have ha := ((rules hf.inj hg.inj (le_max_left _ (4/pop Y)) (le_max_right ..)
    (Cloud.level_nn p) (Cloud.level_le p) q.1 q.2.1 q.2.2 hh')).shift E
  have hq : 4*(N+4:ℝ)^2*(2*δ) ≤ r ∧
      (32/s^16)*(48*(N+4:ℝ)^2*(2*δ)*(2*(16*magnitude q.1 q.2.1 q.2.2))) ≤ r^4/2 := by
    rcases le_total (4/pop J) (4/pop Y) with h|h
    · rw [show δ = _ from max_eq_right h]
      exact enough hr hu hp.pos (hp.le.trans hp.cap) h₂
    rw [show δ = _ from max_eq_left h]
    exact enough hr hu hp.pos (hp.le.trans hp.cap) h₁
  have hs := hp.pos
  exact repeated ha (defect_pack (Cloud.level_nn _) (Cloud.level_le _) _ _)
    ⟨ht.unit,gap_hermitian ..,ht.zero,ht.lower⟩ hr.le hq.1 (by positivity) hq.2
    (fun _ hz => on_axes hp hf hg ht he hh hz) hn

end XY.Square.Strand
