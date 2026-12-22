module

public import XXZ.FaultBill
public import XXZ.WallPlateau

/-!
# Each transformed component retains a witness from the original charge sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem monotone_power (v : Coeff ι) (n : ℕ) (F G : Index ι)
    (h : ¬F ⊆ G) : ((-field v)^n) F G = 0 := by
  induction n generalizing F G with
  | zero =>
    rw [pow_zero,Matrix.one_apply,ite_eq_right (fun hh => h hh.subset)]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply sum_eq_zero
    intro H _
    by_cases hf : F ⊆ H
    · have hh : ¬H ⊆ G := fun k => h (hf.trans k)
      suffices field v H G = 0 by rw [Matrix.neg_apply,this,neg_zero,mul_zero]
      rw [field,locals,Matrix.sum_apply]
      apply sum_eq_zero
      intro A _
      rw [Matrix.smul_apply,create,of_apply,ite_eq_right (fun (ha : Disjoint H A ∧ H ∪ A = G) => hh
        (ha.2 ▸ subset_union_left)),smul_zero]
    · rw [ih F H hf,zero_mul]

theorem monotone_exp (v : Coeff ι) (F G : Index ι) (h : ¬F ⊆ G) :
    exp (-field v) F G = 0 := by
  have hs := (entryLinearMap ℂ ℂ F G).toContinuousLinearMap.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (-field v))
  refine hs.unique ?_
  refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun ?_
  intro n
  change (((n.factorial:ℝ)⁻¹) • (-field v)^n) F G = 0
  rw [Matrix.smul_apply,monotone_power _ _ _ _ h,smul_zero]

theorem transfer_vector {D : ι → Index ι} {v x : Coeff ι} {z : ℂ}
    (hx : x ≠ 0) (he : x ᵥ* wallH D h t = z • x) :
    let y := x ᵥ* exp (-field v)
    y ≠ 0 ∧ y ᵥ* shifted D h t v = z • y := by
  have hh : (x ᵥ* exp (-field v)) ᵥ* exp (field v) = x := by
    rw [vecMul_vecMul,show exp (-field v) * exp (field v) = 1 by
      simpa using cancel (-field v),vecMul_one]
  dsimp only
  constructor
  · intro hy
    rw [hy,zero_vecMul] at hh
    exact hx hh.symm
  rw [shifted,changeBase,← vecMul_vecMul,← vecMul_vecMul,hh,he,smul_vecMul]

end

variable {n : ℤ} {v : Coeff (Edge L)}

theorem represents (hn : HasCount n ψ) (v : Coeff (Edge L)) (F : Index (Edge L))
    (hx : (ψ ᵥ* link L ᵥ* exp (-field v)) F ≠ 0) : Represents F (4*(volume L/2-(n:ℝ))) := by
  by_contra hf
  apply hx
  rw [vecMul_apply,dotProduct]
  apply sum_eq_zero
  intro G _
  by_cases hg : G ⊆ F
  · suffices (ψ ᵥ* link L) G = 0 by rw [this,zero_mul]
    rw [vecMul_apply,dotProduct]
    apply sum_eq_zero
    intro σ _
    by_cases hs : ψ σ = 0
    · simp [hs]
    have hw : walls σ ≠ G := fun he => hf ⟨σ,he ▸ hg,by rw [hn σ hs]⟩
    simp [link,hw]
  rw [col_apply,monotone_exp _ _ _ hg,mul_zero]

end XY.Square.Walls
