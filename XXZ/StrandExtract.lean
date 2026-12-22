module

public import XXZ.StrandRepeat

/-!
# Recovering a directed product by the disk maximum principle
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

def probe (w v : Wave X) : Op X →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun A => br w (A *ᵥ v),
    fun _ _ => by rw [add_mulVec,br_add]⟩,fun c A => by
      simp [smul_mulVec,br_smul]⟩ : Op X →ₗ[ℂ] ℂ)

theorem norm_by_br (ha : 0 ≤ a) (h : ∀ w, ‖br w v‖ ≤ len w*a) : len v ≤ a := by
  have he := h v
  rw [br_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg v),← len_sq,sq] at he
  exact le_of_not_gt (fun hx => hx.not_ge (le_of_mul_le_mul_left he (ha.trans_lt hx)))

theorem extract (ha : 0 ≤ a) (h : ∀ z : ℂ, ‖z‖ = 1 → len ((axis U z)^n *ᵥ v) ≤ a) :
    len (U^n *ᵥ v) ≤ a := by
  apply norm_by_br ha
  intro w
  let f (z : ℂ) := probe w v ((U + (z*z) • Uᴴ)^n)
  have hf : Differentiable ℂ f :=
    (probe w v).differentiable.comp (show Differentiable ℂ (fun z : ℂ => (U+(z*z) • Uᴴ)^n)
      by fun_prop)
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖f z‖ ≤ len w*a*‖(1:ℂ)‖ := by
    have he : U + (z*z) • Uᴴ = z • axis U z := by
      rw [axis,smul_add,smul_smul,smul_smul,mul_comm z (conj z),Complex.conj_mul',hz]
      simp
    dsimp only [f]
    rw [he,smul_pow,map_smul,smul_eq_mul,norm_mul,norm_pow,hz,one_pow,one_mul,norm_one,mul_one]
    exact (Time.bound ..).trans (mul_le_mul_of_nonneg_left (h z hz) (len_nn w))
  have he := Disk.disk_bound hf (differentiable_const (1:ℂ)) (fun _ _ => one_ne_zero) hb
    (z:=0) (by norm_num)
  simp only [f,zero_mul,zero_smul,add_zero,norm_one,mul_one] at he
  exact he

theorem repeated (hr : Rules U H C δ) (hf : Pack X 2 2 U) (hg : Base H v)
    (hs : 0 ≤ r) (hq : 4*(N+4:ℝ)^2*(2*δ) ≤ r) (hd : 0 ≤ D)
    (hb : D*(48*(N+4:ℝ)^2*(2*δ)*(2*C)) ≤ r^4/2)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → Action (axis U z) H r D) (hn : n ≤ N) :
    len (U^n *ᵥ v) ≤ r^n := by
  apply extract (pow_nonneg hs _)
  intro z hz
  exact repeat_bound (hr.axis hz hf) (axis_h ..) hg hs hq hd hb (ha z hz) hn (Run.power _ n) le_rfl

end XY.Square.Strand
