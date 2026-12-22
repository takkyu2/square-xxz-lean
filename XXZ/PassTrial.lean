module

public import XXZ.PassCurrent

/-!
# The resolvent trial at positive frequency and its translation law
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

def trial (t K μ h E ν : ℝ) (ψ : Wave (Site L)) :=
  filterOp (gapOp t K μ h E L) ν *ᵥ (XY.current t L false *ᵥ ψ)

def corrector (ψ v : Wave (Site L)) := scale ψ (Complex.I • v)

theorem fee_bound (ht : 0 < t) (hh : 0 < h) (hν : 0 < ν)
    (hg : FieldGround t K μ h E L ψ) (hr : modulus ψ = ψ) (hi : UniformWave ψ) :
    fee t h ψ (corrector ψ (trial t K μ h E ν ψ)) / volume L ≤
      2*t*G (inBox L ψ) - 2*(hg.lines false).response ν := by
  rw [hg.lines_response hν,← mul_div_assoc,div_le_iff₀ (volume_pos _),sub_mul,
    div_mul_cancel₀ _ (volume_pos _).ne',expand_all,static_eq hr hi,corrector,
    force_eq (Upper.everywhere ht.le hh hg) hr,trial,br_adj,
    (filter_hermitian (gap_hermitian ..) hν).eq,br_ev]
  have hv := kinetic ht.le hh hg (trial t K μ h E ν ψ)
  unfold trial at hv
  linarith only [hv,
    filter_energy (gap_hermitian ..) hg.nonneg hν (XY.current t L false *ᵥ ψ)]

theorem uniform_trial (hi : UniformWave ψ) (t K μ h E ν : ℝ) :
    UniformWave (trial t K μ h E ν ψ) := by
  intro x
  let H := gapOp t K μ h E L
  have hh := move_gap (translation_steps L x) t K μ h E
  have hr : MovesOp (Equiv.addLeft x) (filterOp H ν) (filterOp H ν) :=
    hh.mul (move_inverse ((hh.pow 2).add (MovesOp.smul _ (.one _))))
  change move (Equiv.addLeft x)
    (filterOp H ν *ᵥ (XY.current t L false *ᵥ ψ)) = _
  rw [← hr (XY.current t L false *ᵥ ψ),← (translation_steps L x).flux t false ψ,
    show move (Equiv.addLeft x) ψ = ψ from hi x]
  rfl

def invariant (g : SwapTail.Test (Site L)) :=
  ∀ x : Site L, ∀ σ, g (actConfig (Equiv.addLeft x) σ) = g σ

theorem inv_corrector (hi : UniformWave ψ) (hv : UniformWave v) :
    invariant (corrector ψ v) := by
  intro x σ
  have h₁ : ψ (actConfig (Equiv.addLeft x) σ) = ψ σ := congrFun (hi x) σ
  have h₂ : v (actConfig (Equiv.addLeft x) σ) = v σ := congrFun (hv x) σ
  simp only [corrector,scale,Pi.smul_apply,h₁,h₂]

end XY.Square.Pass
