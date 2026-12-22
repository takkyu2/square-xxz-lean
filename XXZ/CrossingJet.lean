module

public import XXZ.CrossingTop

/-!
# Constant, linear, quadratic and top coefficients for ordered pulse products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {p : ℂ[X]} {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}

structure Jet (M : ℂ → Op Y) (n : ℕ) (A B V : Op Y) : Prop where
  good : Upper.Line n M
  bar : ∀ z, Upper.bar (M z) = M (conj z)
  poly : ∀ φ : Op Y →ₗ[ℂ] ℂ, ∃ p : ℂ[X], p.natDegree ≤ n ∧ (∀ z, p.eval z = φ (M z)) ∧
    p.coeff 0 = φ 1 ∧ p.coeff 1 = φ A ∧ p.coeff 2 = φ B ∧ p.coeff n = φ V

theorem Jet.one (Y : Type) [Fintype Y] :
    Jet (fun _ => 1 : ℂ → Op Y) 0 0 0 1 := by
  refine ⟨Upper.Line.const good_one,fun _ => fixed_one,fun φ => ⟨C (φ 1),by simp,
    fun _ => by simp,coeff_C_zero,?_,?_,coeff_C_zero⟩⟩
  · rw [coeff_C_of_ne_zero (by decide : (1:ℕ) ≠ 0),map_zero]
  rw [coeff_C_of_ne_zero (by decide : (2:ℕ) ≠ 0),map_zero]

theorem bar_smul (W : Op Y) (z : ℂ) : Upper.bar (z • W) = conj z • Upper.bar W := by
  ext σ τ
  exact map_mul (starRingEnd ℂ) _ _

def before (φ : Op Y →ₗ[ℂ] ℂ) (W : Op Y) : Op Y →ₗ[ℂ] ℂ where
  toFun T := φ (W*T)
  map_add' _ _ := by rw [mul_add,map_add]
  map_smul' _ _ := by simp

theorem Jet.step (h : Jet M n A B V) (hw : Upper.Line 1 (pulse W)) (hf : Fixed W) :
    Jet (fun z => pulse W z * M z) (n+1) (W+A) (W*A+B) (W*V) := by
  refine ⟨by rw [add_comm]; exact hw.mul h.good,?_,?_⟩
  · intro z
    rw [map_mul,h.bar,pulse,map_add,map_one,bar_smul,show Upper.bar W = W from hf]
    rfl
  intro φ
  obtain ⟨p,hp,ep,h₀,h₁,h₂,-⟩ := h.poly φ
  obtain ⟨q,hq,eq,g₀,g₁,-,gt⟩ := h.poly (before φ W)
  change q.coeff 0 = φ (W*1) at g₀
  change q.coeff 1 = φ (W*A) at g₁
  change q.coeff n = φ (W*V) at gt
  refine ⟨p+X*q,natDegree_add_le_of_degree_le (by omega)
    (natDegree_mul_le.trans ((Nat.add_le_add natDegree_X_le hq).trans (by omega))),?_,?_,?_,?_,?_⟩
  · intro z
    rw [eval_add,eval_mul,eval_X,ep,eq,pulse,add_mul,one_mul,Matrix.smul_mul,map_add,map_smul]
    rfl
  · rw [coeff_add,coeff_X_mul_zero,h₀,add_zero]
  · rw [coeff_add,coeff_X_mul q 0,h₁,g₀,mul_one,map_add,add_comm]
  · rw [coeff_add,coeff_X_mul q 1,h₂,g₁,map_add,add_comm]
  rw [coeff_add,coeff_X_mul,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp),zero_add,gt]

def row (u : Wave Y) (σ : Config Y) : Op Y →ₗ[ℂ] ℂ where
  toFun A := (A *ᵥ u) σ
  map_add' _ _ := by simp [add_mulVec]
  map_smul' _ _ := by simp [smul_mulVec]

theorem Jet.coefficients (h : Jet M n A B V) (hu : Upper.Law u) (hv : Plain u) (hn : u σ ≠ 0) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ Free p ∧ (∀ z, p.eval (conj z) = conj (p.eval z)) ∧
      p.eval 0 = u σ ∧ p.coeff 1 = (A *ᵥ u) σ ∧ p.coeff 2 = (B *ᵥ u) σ ∧
      p.coeff n = (V *ᵥ u) σ := by
  obtain ⟨p,hp,he,h₀,h₁,h₂,ht⟩ := h.poly (row u σ)
  rw [coeff_zero_eq_eval_zero] at h₀
  change p.eval 0 = ((1:Op Y) *ᵥ u) σ at h₀
  rw [one_mulVec] at h₀
  change ∀ z, p.eval z = (M z *ᵥ u) σ at he
  refine ⟨p,hp,?_,?_,h₀,h₁,h₂,ht⟩
  · intro z hz ht'
    have hh := Shear.row_bound hu σ hn h.good 0 hz
    rw [← he,← he,h₀,ht',norm_zero,mul_zero] at hh
    exact hn (norm_le_zero_iff.mp hh)
  intro z
  rw [he,he,← h.bar]
  simp only [mulVec,dotProduct,map_sum,map_mul,hv _]
  rfl

end XY.Square.Crossing
