module

public import XXZ.RillExpand

/-!
# Spectral lines for a finite strip in the full periodic Fock space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def flow (t : ℝ) (G : Finset (Site L)) :=
  (Complex.I*(t:ℂ)) • ∑ x ∈ G, (bond L x false - (bond L x false)ᴴ)

theorem hermitian (t : ℝ) (G : Finset (Site L)) : (flow t G).IsHermitian := by
  rw [Matrix.IsHermitian,flow,Matrix.conjTranspose_smul,Complex.star_def,map_mul,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul,← smul_neg,Matrix.conjTranspose_sum,
    ← Finset.sum_neg_distrib]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,neg_sub]

theorem force_eq (G : Finset (Site L)) (hp : ∀ σ, ψ σ ≠ 0) (hr : modulus ψ = ψ) (t : ℝ) (v : Wave (Site L)) :
    t * ∑ x ∈ G, Pass.force ψ (scale ψ (Complex.I • v)) (x,false) =
    -(br v (flow t G *ᵥ ψ)).re := by
  have hw (σ) : ψ σ = (‖ψ σ‖:ℂ) := congrFun hr.symm σ
  rw [flow,Matrix.smul_mulVec,Matrix.sum_mulVec,br_smul,br_sum,mul_sum,mul_sum,
    Complex.re_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [Pass.force,br,mul_sum,mul_sum,Complex.re_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro σ _
  conv_rhs => rw [driven,hw (stepAt _ σ)]
  have he := scale_eq hp (Complex.I • v) σ
  simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,
    one_mul,zero_sub] at he
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination -(t * ‖ψ (stepAt (x,false) σ)‖ * Pass.drive (x,false) σ) * he


variable (hg : FieldGround t K μ h E L ψ)

def lines (G : Finset (Site L)) : Lines where
  box := L
  gap := (gap_hermitian t K μ h E L).eigenvalues
  weight i := ‖br (mode (gap_hermitian t K μ h E L) i) (flow t G *ᵥ ψ)‖^2/(G.card:ℝ)
  gap_nn := hg.nonneg
  weight_nn _ := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem expectation (G : Finset (Site L)) (f : ℝ → ℝ) :
    ∑ i, (lines hg G).weight i*f ((lines hg G).gap i) =
      (ev (flow t G *ᵥ ψ) (resolve (gap_hermitian t K μ h E L)
        (fun i => (f ((gap_hermitian t K μ h E L).eigenvalues i):ℂ)))).re / (G.card:ℝ) := by
  rw [resolve_ev,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem lines_moment (G : Finset (Site L)) (n : ℕ) :
    (lines hg G).moment n = (ev (flow t G *ᵥ ψ) (gapOp t K μ h E L ^ n)).re / (G.card:ℝ) := by
  rw [resolve_pow (gap_hermitian t K μ h E L)]
  simpa only [Complex.ofReal_pow,Lines.moment] using expectation hg G (fun x => x^n)

theorem lines_response (hν : 0 < ν) (G : Finset (Site L)) :
    (lines hg G).response ν =
      (ev (flow t G *ᵥ ψ) (filterOp (gapOp t K μ h E L) ν)).re / (G.card:ℝ) := by
  rw [resolve_filter (gap_hermitian t K μ h E L) hν]
  exact expectation hg G (Lines.kernel ν)



theorem moment_odd (G : Finset (Site L)) {n : ℕ} (hn : Odd n) :
    (lines hg G).moment n =
      (ev ψ (adOp (flow t G) ((adOp (fieldOp t K μ h L))^[n] (flow t G)))).re /
        (2*G.card) := by
  rw [lines_moment,← ad_field t K μ h E L,iter_odd
    (gap_hermitian t K μ h E L) (hermitian t G) hg.zero hn]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end XY.Square.Rill
