module

public import XXZ.DriveStatic

/-!
# Static insertions by a local change of generator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem error (hp : Zone p.1 p.2.1) (hc : 0 ≤ C) (hs : 0 < s) (hu : s ≤ 1)
    (hb : s^2*b ≤ 1/2) {A : Op (Site L)} (ha : ‖A‖ ≤ b) (hh : A.IsHermitian) :
    let R := cold p L (s^4)⁻¹
    ‖R * exp (s^2 • tilt p C A) * R - R^2 - s^2 • (R*A*R)‖ ≤
      (2*(C+b)^2*s^2+C*s^4)*s^2 := by
  let R := cold p L (s^4)⁻¹
  have hg := tilt_h hp C hh
  have hv := short_exp hg (cold_h p L (s^4)⁻¹) (s:=s^2)
    (fun i => (mul_le_mul_of_nonneg_left (tilt_high hc ha hg i) (sq_nonneg _)).trans hb)
    (tilt_size hc ha hs hu)
  have hx : ‖s^2 • (R*tilt p C A*R) - s^2 • (R*A*R)‖ ≤ s^2*(C*s^4) := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (wiped hc s hs _) (sq_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hv hx).trans_eq (by ring))

theorem code_static (d : Clock l) (hc : 0 ≤ C) (h : Bound l P)
    (hh : ∀ i, (P i).IsHermitian)
    (hr : ∀ᶠ i in F, Ready (tilt (l.z i) C (P i))) :
    Code d (fun i v => Pulse.val v (P i)) := by
  let Q : Ops l := fun i => d.stop 1 i * exp (d.s i^2 • tilt (l.z i) C (P i)) * d.stop 1 i
  have hs : ∀ᶠ i in F, Kick.Stable (Q i) := by
    filter_upwards [hr,d.stable 1,l.zone] with i hi hj hk
    exact (hj.mul (Kick.stable_exp (tilt_h hk _ (hh i)) hi (sq_nonneg _))).mul hj
  obtain ⟨b,hb⟩ := h
  have he := (d.sq0.const_mul (2*(C+b)^2)).add ((d.zero.pow 4).const_mul C)
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero] at he
  apply code_of_expansion ⟨b,hb⟩ hs he
  have ht := d.sq0.mul_const b
  rw [zero_mul] at ht
  filter_upwards [l.zone,hb,d.small,ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with i hi hj hk hu
  unfold Q
  rw [d.one]
  exact error hi hc (d.pos i) hk hu hj (hh i)

end XY.Square.Drive
