module

public import XXZ.FilmBond

/-!
# Closed grid energy on the full occupation space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open XY XY.Square

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq Y] {n m k : ℕ}
variable {L : ℕ} {t K : ℝ}


theorem real_value (u : Config X → ℝ) (A : Mat (Config X)) :
    (ev (fun x => (u x : ℂ)) (emb _ A)).re = u ⬝ᵥ (A *ᵥ u) := by
  simp only [ev,Complex.conj_ofReal,Matrix.mulVec,dotProduct,emb,RingHom.mapMatrix_apply,
    Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem real_norm (u : Config X → ℝ) :
    mass (fun x => (u x : ℂ)) = u ⬝ᵥ u := by
  simp only [mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,dotProduct]
  simp only [sq]

theorem load_closed (ht : 0 ≤ t) (hk : 0 ≤ K) (v : Wave (Site L)) :
    (ev v (loadGrid L (closed (coef t K) (L+3)))).re =
      -XY.Square.Bath.raw (frame ht hk) v := by
  simp only [closed,map_neg,map_add,map_sum,ev_neg,ev_add,ev_sum,Complex.neg_re,
    Complex.add_re,Complex.re_sum,load_edge ht hk,XY.Square.Bath.raw,
    Fintype.sum_bool,Fintype.sum_prod_type,step,project,Bool.false_eq_true,ite_true,
    ite_false,Prod.mk_add_mk,Int.cast_zero,Int.cast_one,add_zero]
  rfl

theorem closed_bound (ht : 0 ≤ t) (hk : 0 ≤ K) (hl : Even (L+3)) :
    Rayleigh (closed (coef t K) (L+3)) (-4*(boxPressure t K (2*K) L - K/2)*volume L) := by
  rw [← move_rayleigh (flat L)]
  intro u
  let v : Wave (Site L) := fun x => u x
  have h := XY.Square.Bath.raw_limit (frame ht hk) _
    (XY.Square.Bath.raw_upper hl _ (t := t) (K := K) rfl rfl rfl) v
  have h₀ : mass v = u ⬝ᵥ u := real_norm _
  have h₁ := load_closed ht hk v
  change (ev (fun x => (u x : ℂ)) (emb _ (move (flat L) _))).re = _ at h₁
  rw [real_value] at h₁
  rw [h₀] at h
  linarith only [h,h₁]

end SquareBand.Film
