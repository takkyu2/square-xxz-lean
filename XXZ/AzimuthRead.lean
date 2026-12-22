module

public import XXZ.AzimuthScalar

/-!
# Finite spectral calculus on a sampled ladder Gram matrix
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

theorem gramH (A : Op X) : (Aᴴ*A).IsHermitian := isHermitian_conjTranspose_mul_self A
def readout (A : Op X) (f : ℝ → ℝ) :=
  resolve (gramH A) (fun i => ↑(f ((gramH A).eigenvalues i)))

theorem read_one (A : Op X) : readout A (fun _ => 1) = 1 := by
  simp only [readout,Complex.ofReal_one,resolve_one]

theorem read_id (A : Op X) : readout A (fun x => x) = Aᴴ*A := resolve_eq (gramH A)

theorem read_mul (A : Op X) (f g : ℝ → ℝ) :
    readout A f * readout A g = readout A (fun x => f x*g x) := by
  simp only [readout,resolve_mul,Complex.ofReal_mul]

theorem read_add (A : Op X) (f g : ℝ → ℝ) :
    readout A f + readout A g = readout A (fun x => f x+g x) := by
  simp only [readout,resolve_add,Complex.ofReal_add]

theorem read_sub (A : Op X) (f g : ℝ → ℝ) :
    readout A f - readout A g = readout A (fun x => f x-g x) := by
  simp only [readout,resolve_sub,Complex.ofReal_sub]

theorem read_smul (A : Op X) (f : ℝ → ℝ) (r : ℝ) :
    (r:ℂ) • readout A f = readout A (fun x => r*f x) := by
  simp only [readout,resolve_smul,Complex.ofReal_mul]

theorem read_real (A : Op X) (f : ℝ → ℝ) : (readout A f)ᴴ = readout A f :=
  (resolve_real (gramH A) (fun i => f ((gramH A).eigenvalues i))).eq

theorem spectrum (ha : ‖A‖ ≤ 1) (i) :
    0 ≤ (gramH A).eigenvalues i ∧ (gramH A).eigenvalues i ≤ 1 := by
  refine ⟨(posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i,?_⟩
  rw [← mode_energy (gramH A) i]
  apply (Complex.re_le_norm _).trans
  rw [ev_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
  simpa using Cloud.matrix_le (mode_unit (gramH A) i).le ha

theorem read_norm (ha : ‖A‖ ≤ 1) {f : ℝ → ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |f x| ≤ c) : ‖readout A f‖ ≤ c := by
  rw [readout,Ray.norm_resolve,pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h _ (spectrum ha i).1 (spectrum ha i).2

theorem read_le (ha : ‖A‖ ≤ 1) {f g : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x ≤ g x) (v : Wave X) :
    (ev v (readout A f)).re ≤ (ev v (readout A g)).re := by
  unfold readout
  rw [resolve_ev,resolve_ev]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (spectrum ha i).1 (spectrum ha i).2)
    (sq_nonneg _)

end XY.Square.Azimuth
