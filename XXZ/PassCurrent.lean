module

public import XXZ.PassForm

/-!
# Fock weights for the Peierls contact term and the linear current
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder
open XY.Square.Tile

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}

theorem driven (x : Site L) (ψ : Wave (Site L)) (σ) :
    ((bond L x false - (bond L x false)ᴴ) *ᵥ ψ) σ =
    (drive (x,false) σ : ℂ) * ψ (stepAt (x,false) σ) := by
  rw [bond,sub_mulVec,Pi.sub_apply,hop_adj,hop_action (neighbor_ne L x false),
    hop_action (neighbor_ne L x false).symm,Equiv.swap_comm _ x]
  simp only [drive,XY.bit,tip,stepAt,SwapTail.turn_apply]
  have hx := Bool.eq_false_or_eq_true (σ x)
  have hy := Bool.eq_false_or_eq_true (σ (x + project L (step false)))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

theorem even_drive (x : Site L) (ψ : Wave (Site L)) (σ) :
    ((bond L x false + (bond L x false)ᴴ) *ᵥ ψ) σ =
    ((drive (x,false) σ ^ 2 : ℝ) : ℂ) * ψ (stepAt (x,false) σ) := by
  rw [bond,exchange_action (neighbor_ne L x false)]
  simp only [drive,XY.bit,tip,stepAt,SwapTail.turn_apply]
  have hx := Bool.eq_false_or_eq_true (σ x)
  have hy := Bool.eq_false_or_eq_true (σ (x + project L (step false)))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

theorem static_eq (hr : modulus ψ = ψ) (hi : UniformWave ψ) :
    ∑ x, static ψ (x,false) = 2*volume L*G (inBox L ψ) := by
  have hp (σ) : ψ σ = (‖ψ σ‖:ℂ) := congrFun hr.symm σ
  have ha (x) : static ψ (x,false) = (ev ψ (bond L x false + (bond L x false)ᴴ)).re := by
    rw [ev,Complex.re_sum]
    exact sum_congr rfl fun σ _ => by
      conv_rhs => rw [even_drive,hp σ,hp (stepAt _ σ)]
      simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
  simp only [ha,ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,sum_add_distrib,
    ← Complex.re_sum,← ev_sum,hi.total_bond,axisPair,G]
  ring

theorem force_eq (hp : ∀ σ, ψ σ ≠ 0) (hr : modulus ψ = ψ) (t : ℝ) (v : Wave (Site L)) :
    t * ∑ x, force ψ (scale ψ (Complex.I • v)) (x,false) =
    -(br v (XY.current t L false *ᵥ ψ)).re := by
  have hw (σ) : ψ σ = (‖ψ σ‖:ℂ) := congrFun hr.symm σ
  rw [XY.current,Matrix.smul_mulVec,Matrix.sum_mulVec,br_smul,br_sum,mul_sum,mul_sum,
    Complex.re_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [force,br,mul_sum,mul_sum,Complex.re_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro σ _
  conv_rhs => rw [driven,hw (stepAt _ σ)]
  have he := scale_eq hp (Complex.I • v) σ
  simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,
    one_mul,zero_sub] at he
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination -(t * ‖ψ (stepAt (x,false) σ)‖ * drive (x,false) σ) * he

end XY.Square.Pass
