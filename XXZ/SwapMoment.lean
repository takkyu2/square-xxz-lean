module

public import XXZ.SwapRiesz

/-!
# Local occupation projections and mixed moments at a positive source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} [Fintype X] {A : Op X} {u v : Wave X} {ψ : Wave (Site L)}

def pin (x : X) (b : Bool) : Op X := ladder x b * ladder x (!b)

theorem pin_apply (x : X) (b : Bool) (σ : Config X) :
    (pin x b *ᵥ u) σ = if σ x = b then u σ else 0 := by
  rw [pin,← mulVec_mulVec,ladder_apply,ladder_apply]
  by_cases hx : σ x = b
  · subst b
    simp
  simp [hx]

theorem br_bound (hu : mass u ≤ 1) (hv : mass v ≤ 1) : ‖br u v‖ ≤ 1 := by
  have he : ‖br u v‖ ≤ √(mass u) * √(mass v) := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,Complex.norm_conj]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  exact he.trans (by simpa using mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem gap_ad :
    adOp (gapOp t K μ h E L) = adOp (fieldOp t K μ h L) := by
  funext T
  simp only [gapOp,adOp,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

theorem moment_bound (hg : FieldGround t K μ h E L ψ) (hh : h ∈ Set.Icc (0:ℝ) 1)
    {v : Wave (Site L)} (hv : mass v ≤ 1) (x : Site L) (b : Bool) (n : ℕ) :
    ‖br v (gapOp t K μ h E L ^ n *ᵥ (pin x b *ᵥ ψ))‖ ≤ Jet.grow (32*B t K μ) n := by
  let F : Dual L := {
    toFun := fun Q => br v (Q *ᵥ ψ)
    map_add' := fun U V => by rw [add_mulVec,br_add]
    map_smul' := fun c U => by simp only [smul_mulVec,br_smul,RingHom.id_apply,smul_eq_mul] }
  have hF (w : Word Cell) (_ : w.length ≤ 4*(n+1)) : ‖readAt x F w‖ ≤ 1 :=
    br_bound hv ((word_contracts (relabel (shiftMap L x) w) ψ).trans hg.unit.le)
  have he := (field_within t K μ hh).iter_bound (B_pos ..) zero_le_one n hF
    [(0,b),(0,!b)] (by simp)
  rw [layer_iter,field_total,← gap_ad (E:=E),mul_one] at he
  have hz : atSite x [(0,b),(0,!b)] = pin x b := by simp [atSite,pin,shiftMap]
  rw [hz] at he
  rw [← iter_action hg.zero]
  exact he

theorem res_moment (hg : FieldGround t K μ h E L ψ) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 ≤ s) {v : Wave (Site L)} (hv : mass v ≤ 1) (x : Site L) (b : Bool) (n : ℕ) :
    |(br v (res (gap_hermitian t K μ h E L) s *ᵥ
      (gapOp t K μ h E L ^ n *ᵥ (pin x b *ᵥ ψ)))).re| ≤ Jet.grow (32*B t K μ) n := by
  have hu := res_small (gap_hermitian t K μ h E L) hg.nonneg hs v
  rw [one_pow,one_mul] at hu
  have he := moment_bound hg hh (hu.trans hv) x b n
  rw [br_adj,(symm _ _).eq] at he
  exact (Complex.abs_re_le_norm _).trans he

end XY.Square.SwapTail
