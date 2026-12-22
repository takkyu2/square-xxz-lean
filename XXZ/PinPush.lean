module

public import XXZ.PinLift

/-!
# Monotonicity for sums of real sources
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

structure Push (φ : Op X →L[ℂ] ℂ) (B : Op X) : Prop where
  ready : Ready B
  inc : ∀ {A}, Ready A → ‖φ (exp A)‖ ≤ ‖φ (exp (A+B))‖

theorem Push.of_lift (h : Ready B) (hu : ∀ s : ℝ, 0 ≤ s → Lift φ (exp (s • B))) :
    Push φ B := by
  refine ⟨h,?_⟩
  intro A ha
  have ht := (φ.continuous.continuousAt.tendsto.comp (lie_product A B)).norm
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : 0 ≤ dt n := by unfold dt; positivity
  have hh := (hu _ hd).compare (ha.good hd) (h.good hd) n
  have he : exp (dt n • A)^n = exp A := by
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    simp [dt,hn.ne']
  rw [he] at hh
  exact hh

theorem Push.add (ha : Push φ A) (hb : Push φ B) : Push φ (A + B) := by
  refine ⟨ha.ready.add hb.ready,?_⟩
  intro T ht
  rw [← add_assoc]
  exact (ha.inc ht).trans (hb.inc (ht.add ha.ready))

theorem Push.zero (φ : Op X →L[ℂ] ℂ) : Push φ 0 := by
  refine ⟨fun s _ => ?_,by simp⟩
  rw [smul_zero,show (0 : Op X) = (0:ℂ) • (1:Op X) by simp,basis_smul,basis_one]
  exact scalar_gen _

theorem Push.sum {ι : Type*} {F : ι → Op X} (S : Finset ι)
    (h : ∀ i, Push φ (F i)) : Push φ (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using Push.zero φ
  | @insert a S hs ih => rw [sum_insert hs]; exact (h a).add ih

end XY.Square.Pin
