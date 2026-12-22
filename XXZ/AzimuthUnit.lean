module

public import XXZ.AzimuthRead

/-!
# A contraction with the charge of the original ladder sample
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

def unit (A : Op X) (n : ℕ) := A * readout A (fun x => gain x n)
def errorTerm (A : Op X) := 1-Aᴴ*A
def factor (A : Op X) := 1+((1/2:ℝ):ℂ) • errorTerm A

theorem error_real (A : Op X) : (errorTerm A)ᴴ = errorTerm A :=
  (isHermitian_one.sub (gramH A)).eq

theorem factor_real (A : Op X) : (factor A)ᴴ = factor A := by
  simp only [factor,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,error_real]

theorem unit_zero (A : Op X) : unit A 0 = A := by rw [unit]; simp only [gain,read_one,mul_one]

theorem unit_gram (A : Op X) (n : ℕ) :
    (unit A n)ᴴ * unit A n = readout A (fun x => mag x n) := by
  rw [unit,conjTranspose_mul,read_real,← mul_assoc,mul_assoc _ Aᴴ A,← read_id A,read_mul,read_mul]
  congr 1; funext x; unfold mag; ring

theorem unit_error (A : Op X) (n : ℕ) :
    errorTerm (unit A n) = readout A (fun x => 1-mag x n) := by
  rw [errorTerm,unit_gram,← read_one A,read_sub]

theorem unit_factor (A : Op X) (n : ℕ) :
    factor (unit A n) = readout A (fun x => inc (mag x n)) := by
  rw [factor,unit_error,read_smul,← read_one A,read_add]
  congr 1; funext x; unfold inc; ring

theorem unit_succ (A : Op X) (n : ℕ) :
    unit A (n+1) = unit A n * factor (unit A n) := by
  rw [unit_factor,unit,unit,mul_assoc,read_mul]
  rfl

theorem unit_star (A : Op X) (n : ℕ) : (unit A n)ᴴ = unit Aᴴ n := by
  induction n with
  | zero => rw [unit_zero,unit_zero]
  | succ n ih =>
    rw [unit_succ,unit_succ,conjTranspose_mul,factor_real,← ih]
    simp only [factor,errorTerm,conjTranspose_conjTranspose,Matrix.add_mul,Matrix.mul_add,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,mul_assoc]

theorem unit_le (ha : ‖A‖ ≤ 1) (n : ℕ) : ‖unit A n‖ ≤ 1 := by
  have he : ‖(unit A n)ᴴ * unit A n‖ ≤ 1 := by
    rw [unit_gram]
    exact read_norm ha zero_le_one fun _ hx hy => by rw [abs_of_nonneg (mag_nn hx n)]; exact mag_le hy n
  rw [← star_eq_conjTranspose,CStarRing.norm_star_mul_self] at he
  nlinarith

theorem error_le (ha : ‖A‖ ≤ 1) : ‖errorTerm A‖ ≤ 1 := by
  rw [← unit_zero A,unit_error]
  refine read_norm ha zero_le_one fun x hx hy => ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (mag_le hy _))]
  exact sub_le_self _ (mag_nn hx _)

theorem factor_le (ha : ‖A‖ ≤ 1) : ‖factor A‖ ≤ 2 := by
  rw [← unit_zero A,unit_factor]
  refine read_norm ha (by norm_num) fun x hx hy => ?_
  obtain ⟨h₁,h₂⟩ := inc_unit (mag_nn hx 0) (mag_le hy 0)
  rw [abs_of_nonneg (zero_le_one.trans h₁)]
  exact h₂

end XY.Square.Azimuth
