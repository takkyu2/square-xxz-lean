module

public import XXZ.AimScore

/-!
# Comparison with the modulus and size of the total excess at an optimum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {P : Marks X} {J : Marks (Site L)}

theorem mod_score (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ)
    (hu : mass u = 1) : -r * cost q u + J.stack (light (modulus u)) ≤ J.value q r t := by
  have hh := value_ge hq hr J t ((mass_modulus _).trans hu)
  rw [Marks.score,Marks.delta,clear,clear,sub_self,mul_zero,add_zero] at hh
  exact le_trans (add_le_add (mul_le_mul_of_nonpos_left (cost_mod hq.pos.le _)
    (neg_nonpos.mpr hr)) le_rfl) hh

theorem mod_stack (P : Marks X) (v : Wave X) :
    P.stack (light v) ≤ P.stack (light (modulus v)) := by
  have hh := P.comp (rise v)
  linarith only [hh,rise v P.left,rise v P.right]

theorem value_min (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ) :
    J.value q r 0 ≤ J.value q r t := by
  obtain ⟨u,hu,he⟩ := value_at hq hr J 0
  rw [he,Marks.score,zero_mul,add_zero]
  exact le_trans (add_le_add le_rfl (mod_stack _ _)) (mod_score hq hr J t hu)

theorem value_nn (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ) :
    0 ≤ J.value q r t := by
  have hh := mod_score hq hr J t (ground q L).1
  rw [cost_eq,(ground q L).1,mul_one,← show bottom q L =
    energy q.1 q.2.1 q.2.2 L (vector q L) from rfl,sub_self,mul_zero,zero_add] at hh
  have hu (x) : 0 ≤ light (modulus (vector q L)) x := le_trans (by positivity) (bright _ _)
  have h := J.lower (hu _) (hu _) (fun _ _ => hu _)
  rw [mul_zero] at h
  exact h.trans hh

theorem score_le (q : Parameters) (r t : ℝ) (J : Marks (Site L)) (hu : mass u = 1) :
    J.score q r t u + r * cost q u ≤ 4+2*|t| := by
  have hh := (le_abs_self (t*J.delta u)).trans_eq (abs_mul ..)
  have hn := mul_le_mul_of_nonneg_left (delta_bound J hu) (abs_nonneg t)
  unfold Marks.score
  linarith only [hh,hn,(abs_le.mp (stack_bound J hu)).2]

theorem value_bound (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ) :
    J.value q r t ≤ 4 + 2*|t| := by
  obtain ⟨u,hu,he⟩ := value_at hq hr J t
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg hr (cost_nn _ _))).trans (score_le q r t J hu)

end XY.Square.Aim
