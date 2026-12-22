module

public import XXZ.FrostUniform
public import XXZ.CuspFinite

/-!
# Products of two staggered readings on every even torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem sign_at (ho : 2 ∣ L+3) (x : Site L) (y : Cell) :
    (Crown.sign ho (shiftMap L x y):ℝ) = (Crown.sign ho x:ℝ) * stagger y := by
  let f (u : Cell) := (Crown.sign ho (shiftMap L x u):ℝ) * stagger u
  have hh (a u) : f (u + step a) = f u := by
    have ha : shiftMap L x (u + step a) = tip (shiftMap L x u,a) := by
      simp [shiftMap,tip,add_assoc]
    simp [f,ha,sign_tip,stagger_add]
  have he := constant_of_steps f hh y
  simp only [f,stagger_zero,mul_one,shiftMap,project_zero,add_zero] at he
  rw [← he, mul_assoc,stagger_unit,mul_one]
  rfl

theorem signs (ho : 2 ∣ L+3) (i : Site L) (x y : Cell) :
    (Crown.sign ho (shiftMap L i x):ℝ) * Crown.sign ho (shiftMap L i y) = stagger x * stagger y := by
  rw [sign_at,sign_at,mul_mul_mul_comm]
  simp only [Crown.sign]
  split <;> simp

theorem read_pair (ho : 2 ∣ L+3) (hv : mass ψ = 1) (x y : Site L) :
    (ev ψ (diag fun σ => reading ho x σ * reading ho y σ)).re =
      4 * Crown.sign ho x * Crown.sign ho y *
      ((ev ψ (hop x x * hop y y)).re - ((ev ψ (hop x x)).re + (ev ψ (hop y y)).re)/2 + 1/4) := by
  have hd : (diag fun σ => reading ho x σ * reading ho y σ) =
      diag (reading ho x) * diag (reading ho y) := by simp [diag,diagonal_mul_diagonal]
  rw [hd,read_spin,read_spin,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  simp only [spinZ,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
    ev_sub,ev_smul,ev_one,hv,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

end XY.Square.Frost
