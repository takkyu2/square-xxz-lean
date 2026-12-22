module

public import XXZ.FaintUniform

/-!
# Stationarity of a maximal transverse component against every soft direction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def shortfall (p : Parameters) (v : Wave X) (x : X) :=
  magnetization p * mass v - 2*(ev v (ladder x false)).re

def derivative (p : Parameters) (v w : Wave X) (x : X) :=
  magnetization p * (br v w).re - ((br v (ladder x false *ᵥ w)).re +
    (br w (ladder x false *ᵥ v)).re)

theorem shortfall_add (p : Parameters) (v w : Wave X) (x : X) (s : ℝ) :
    shortfall p (v + (s:ℂ) • w) x =
      shortfall p v x + 2*s*derivative p v w x + s^2*shortfall p w x := by
  have he := congrArg Complex.re (br_self (v + (s:ℂ) • w))
  rw [add_br,br_add,br_add,br_self,br_smul,smul_br,br_self,mass_smul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.conj_ofReal] at he
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,br_re_flip w v] at he
  rw [shortfall,← he,← br_ev,mulVec_add,mulVec_smul,add_br,br_add,br_add,br_smul,smul_br,
    br_ev,br_smul,smul_br,br_ev]
  simp only [shortfall,derivative,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem shortfall_le (p : Parameters) (v : Wave X) (x : X) :
    shortfall p v x ≤ (magnetization p+1)*mass v := by
  have hh := (abs_le.mp (Profile.x_le v x)).1
  rw [pauliX,← show (ladder x false)ᴴ = ladder x true from ladder_adj ..,
    ev_add,Complex.add_re,ev_adjoint,Complex.conj_re] at hh
  unfold shortfall
  linarith only [hh]

theorem Mild.shortfall (h : Mild l α) (ht : 0 < p.1) (he : 0 < ε) (j : Pts l) :
    ∀ᶠ i in F, -ε ≤ Faint.shortfall p (α i) (j i) := by
  obtain ⟨D,hd,hu⟩ := h.small.bound
  let δ := (ε/2)/(D+1)
  have hh : 0 < δ := by unfold δ; positivity
  have hz : δ*(D+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hu,h.site ht (lt_add_of_pos_right _ hh) (half_pos he) j] with i hi hj
  unfold Faint.shortfall
  linarith only [hz,hj,hh,mul_le_mul_of_nonneg_left hi hh.le]

end XY.Square.Faint
