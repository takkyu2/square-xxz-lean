module

public import XXZ.FilmSeam
public import XXZ.BathLimit

/-!
# Recovering the two occupation matrices at each grid site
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


/-- Preserve the enumeration used in the real strip, before occupation-space imports. -/
scoped instance (priority := high+100) rowSet (n : ℕ) : Fintype (Row n) := Pi.instFintype
scoped instance (priority := high+100) gridSet (n m : ℕ) : Fintype (Grid n m) := Pi.instFintype

def flat (L : ℕ) : Grid (L+3) (L+3) ≃ Config (Site L) :=
  (Equiv.curry (Fin (L+3)) (Fin (L+3)) Bool).symm

theorem flat_action (p h : Fin (L+3)) (D : Mat Bool) :
    move (flat L) (atOne h (atOne p D)) = (View.point Bool ((h,p) : Site L)).op D := by
  rw [atOne_op,atOne_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  constructor
  · intro ht
    constructor
    · intro i hi
      funext q
      exact ht (i,q) (fun e => hi (congrArg Prod.fst e))
    · intro q hq
      exact ht (h,q) (fun e => hq (congrArg Prod.snd e))
  · rintro ⟨hh,hp⟩ ⟨i,q⟩ he
    change x i q = y i q
    by_cases hi : i = h
    · subst i; exact hp q (fun hq => he (Prod.ext rfl hq))
    · exact congrFun (hh i hi) q

abbrev emb (X : Type) [Fintype X] [DecidableEq X] : Mat X →+* Matrix X X ℂ :=
  Complex.ofRealHom.mapMatrix

theorem emb_scale [DecidableEq X] (A : Mat X) (r : ℝ) :
    emb X (r • A) = (r : ℂ) • emb X A := by
  ext x y
  exact Complex.ofReal_mul _ _

def unit (b : Bool) : Mat Bool :=
  Matrix.of fun x y => if x = b ∧ y = !b then 1 else 0

theorem read_unit (i : X) (b : Bool) :
    emb (Config X) (atOne i (unit b)) = ladder i b := by
  rw [atOne_op]
  ext x y
  change (((View.point Bool i).op (unit b) x y : ℝ) : ℂ) = _
  have hf : y = Function.update x i (!b) ↔ (∀ j, j ≠ i → x j = y j) ∧ y i = !b := by
    constructor
    · rintro rfl; simp +contextual
    · rintro ⟨h,e⟩
      funext j
      by_cases hj : j = i
      · simp [hj,e]
      simp [hj,h j hj]
  simp only [View.op_apply,View.point,unit,Matrix.of_apply,ladder,hf]
  split_ifs <;> norm_num <;> tauto

theorem read_letters (i : X) :
    emb (Config X) (atOne i (letter 0)) = pauliZ i ∧
    emb (Config X) (atOne i (letter 1)) = pauliX i ∧
    emb (Config X) (atOne i (letter 2)) = -skewY i := by
  have h₀ : letter 0 = 1 - (2 : ℝ) • (unit true * unit false) := by
    ext x y
    cases x <;> cases y <;>
      norm_num [letter,unit,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_bool]
  have h₁ : letter 1 = unit false + unit true := by
    ext x y; cases x <;> cases y <;> norm_num [letter,unit]
  have h₂ : letter 2 = -(unit false - unit true) := by
    ext x y; cases x <;> cases y <;> norm_num [letter,unit]
  rw [h₀,h₁,h₂]
  simp only [map_add,map_mul,map_neg,map_sub,map_one,map_smul,emb_scale,read_unit,
    Complex.ofReal_ofNat,and_true,pauliZ,pauliX,skewY,hop]

end SquareBand.Film
