module

public import XXZ.StrandRule

/-!
# Double commutators of powers of self-adjoint projections of the defect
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

def axis (U : Op X) (z : ℂ) := conj z • U + z • Uᴴ

omit [Fintype X] in
theorem axis_h (U : Op X) (z : ℂ) : (axis U z).IsHermitian := by
  rw [IsHermitian,axis,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_conjTranspose,Complex.star_def,starRingEnd_self_apply,add_comm]

omit [Fintype X] in
theorem Letter.eq_of_h (h : Letter U A) (hu : U.IsHermitian) : A = U :=
  h.elim id (fun he => he.trans hu.eq)

theorem Rules.axis (hr : Rules U H C δ) {z : ℂ} (hz : ‖z‖ = 1)
    (hb : Pack X 2 2 U) : Rules (Strand.axis U z) H (2*C) (2*δ) := by
  refine ⟨mul_nonneg (by norm_num) hr.nonneg,mul_nonneg (by norm_num) hr.price,?_,?_,?_⟩
  · intro A hA
    rw [hA.eq_of_h (axis_h ..)]
    apply ((Pack.scale (conj z) hb).add (Pack.scale z hb.adj)).bound
    rw [Complex.norm_conj,hz]; norm_num
  · intro A hA
    rw [hA.eq_of_h (axis_h ..),Strand.axis,linear_ad,smul_ad,smul_ad]
    apply ((Pack.scale _ (hr.field U (Or.inl rfl))).add
      (Pack.scale _ (hr.field Uᴴ (Or.inr rfl)))).bound
    rw [Complex.norm_conj,hz]
    linarith
  intro A hA k b B hg
  rw [hA.eq_of_h (axis_h ..),Strand.axis,linear_ad,smul_ad,smul_ad]
  apply ((Pack.scale _ (hr.exchange U (Or.inl rfl) hg)).add
    (Pack.scale _ (hr.exchange Uᴴ (Or.inr rfl) hg))).bound
  rw [Complex.norm_conj,hz]
  linarith

theorem Run.eq_of_h (h : Run U n A) (hu : U.IsHermitian) : A = U^n := by
  induction h with
  | one => exact (pow_zero _).symm
  | step ha _ ih => rw [ha.eq_of_h hu,ih,pow_succ']

theorem jacobi (h : Commute A B) (H : Op X) :
    adOp A (adOp B H) = adOp B (adOp A H) := by
  unfold adOp
  rw [mul_sub,← mul_assoc A B,h.eq]
  have he := congrArg (fun T => H*T) h.eq
  noncomm_ring [he]

theorem Run.double (hr : Rules U H C δ) (hu : U.IsHermitian) (h : Run U (n+1) A) :
    Trail U (n+n) 4 ((n+1:ℝ)*((n+1:ℝ)*(3*δ*C))) (adOp Aᴴ (adOp A H)) := by
  apply h.adj.derive
  intro W hw
  have hc : Commute W A := by rw [hw.eq_of_h hu,h.eq_of_h hu]; exact Commute.self_pow ..
  rw [jacobi hc]
  exact h.exchange hr (hr.field _ hw)

end XY.Square.Strand
