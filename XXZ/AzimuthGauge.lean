module

public import XXZ.AzimuthUnit

/-!
# Polar overlap, contraction and the norm of the discarded radial part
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
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

theorem forward (ha : ‖A‖ ≤ 1) (v : Wave X) (n : ℕ) :
    mass (A *ᵥ v) ≤ (br (unit A n *ᵥ v) (A *ᵥ v)).re := by
  rw [br_mul,unit,conjTranspose_mul,read_real,mul_assoc]
  have he := congrArg Complex.re (ev_square v A)
  rw [Complex.ofReal_re] at he
  rw [← he,← read_id A,read_mul]
  exact read_le ha (fun x hx hy => le_mul_of_one_le_left hx (gain_ge hx hy n)) v

theorem removed (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (n : ℕ) :
    mass (A *ᵥ (errorTerm (unit A n) *ᵥ v)) ≤ down n := by
  rw [mulVec_mulVec,unit_error]
  have he := congrArg Complex.re (ev_square v (A * readout A (fun x => 1-mag x n)))
  rw [Complex.ofReal_re,conjTranspose_mul,read_real,← mul_assoc,mul_assoc _ Aᴴ A,← read_id A,
    read_mul,read_mul] at he
  rw [← he]
  have hh (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
      (1-mag x n)*x*(1-mag x n) ≤ down n := by
    rw [mul_comm _ x]
    exact (mul_le_of_le_one_right (mul_nonneg hx (sub_nonneg.mpr (mag_le hy _)))
      (sub_le_self _ (mag_nn hx _))).trans (attenuate hx hy _)
  apply (read_le ha hh v).trans_eq
  have hc : readout A (fun _ => down n) = (↑(down n):ℂ) • 1 := by
    rw [← read_one A,read_smul]; simp
  rw [hc,ev_smul,ev_one,hv,Complex.ofReal_one,mul_one,Complex.ofReal_re]

theorem pressure_drop (A : Op X) (n : ℕ) (v : Wave X) :
    (ev v (errorTerm (unit A n))).re = mass v - mass (unit A n *ᵥ v) := by
  rw [errorTerm,ev_sub,ev_one,ev_square,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]

theorem capture (ha : ‖A‖ ≤ 1) (n : ℕ) (v : Wave X) :
    mass (unit A n *ᵥ v) ≤ mass v := by
  have h := Pulse.mass_bound v (unit A n)
  exact h.trans (mul_le_of_le_one_left (mass_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (unit_le ha n)))

end XY.Square.Azimuth
