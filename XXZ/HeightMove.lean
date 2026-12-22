module

public import XXZ.HeightFour

/-!
# Move a particle between vacancies relative to a common occupied anchor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j x y z : Site L} {σ τ : Config (Site L)} {t₀ K μ h E : ℝ}

theorem off (hn : y ≠ x) : toggle x σ y = σ y := by simp [toggle,hn]

theorem diff (hx : σ x = true) (hy : σ y = false) : x ≠ y := by
  rintro rfl
  simp [hx] at hy

theorem swap_bits (x y : Site L) (σ) : toggle x (toggle y σ) = toggle y (toggle x σ) := by
  by_cases he : x = y
  · rw [he]
  funext j
  by_cases hx : j = x
  · subst j
    simp [toggle,he]
  by_cases hy : j = y
  · subst j
    simp [toggle,hx]
  simp [toggle,hx,hy]

theorem rotate (hu : Upper.Law (modulus ψ)) (hp : ∀ τ, ψ τ ≠ 0)
    (hj : σ j = true) (hz : σ z = true) (hx : σ x = false) (hy : σ y = false)
    (hne : z ≠ j) (hxy : x ≠ y) :
    ‖ψ (SwapTail.turn z x σ)‖ * ‖ψ (lift j y σ)‖ ≤
      4*(‖ψ σ‖*‖ψ (SwapTail.turn z y (lift j x σ))‖ + ‖ψ (lift j x σ)‖*‖ψ (SwapTail.turn z y σ)‖) := by
  have hty : lift j y σ y = true := by simp [lift_eq,toggle,(diff hj hy).symm,hy]
  have htz : lift j y σ z = true := by rw [lift_eq,off (diff hz hy),off hne,hz]
  have htj : lift j y σ j = false := by rw [lift_eq,off (diff hj hy)]; simp [toggle,hj]
  have htx : lift j y σ x = false := by rw [lift_eq,off hxy,off (diff hj hx).symm,hx]
  have hk : lift j x σ z = true := by rw [lift_eq,off (diff hz hx),off hne,hz]
  have hl : lift j x σ y = false := by rw [lift_eq,off hxy.symm,off (diff hj hy).symm,hy]
  have hm : both y z j x = hop y j * hop z x := by
    unfold both hop
    rw [mul_assoc,mul_assoc,← mul_assoc (ladder z true),← mul_assoc (ladder j false),
      ladder_commute hne true false]
  have h := plucker hu (Faint.abs_positive ψ)
    (fun τ => show 0 < ‖ψ τ‖ from norm_pos_iff.mpr (hp _)) hty htz htj htx
  rw [hm,← mulVec_mulVec,bits hty htj,bits hty htj,bits htz htx,bits hty htx,bits htz htj,
    lift_eq,toggle_twice,toggle_twice j,bits hz hx,swap_bits z y (toggle j σ),
    swap_bits x y (toggle z _),swap_bits x z (toggle j σ),swap_bits j y (toggle z _),swap_bits j z,
    toggle_twice j] at h
  rw [← lift_out hz hx,← lift_out hk hl,← lift_out hz hy]
  simpa only [lift_eq,modulus,Complex.norm_real,Real.norm_eq_abs,abs_norm] using h

end XY.Square.Height
