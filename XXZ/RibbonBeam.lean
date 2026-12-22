module

public import XXZ.RibbonLimit
public import XXZ.PinResponse

/-!
# Nonvanishing partition functions in arbitrary one-dimensional complex fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ribbon

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {S : Set ℂ}
variable {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}

def beam (A B : Op X) (z : ℂ) := A + z • B

def top (A B : Op X) (x : ℝ) := Pin.peak (beam A B x)

omit [Fintype X] in
theorem herm (ha : A.IsHermitian) (hb : B.IsHermitian) (x : ℝ) :
    (beam A B x).IsHermitian := ha.add (herm_scaled hb x)

theorem eval (A B : Op X) (v : Wave X) (x : ℝ) :
    (ev v (beam A B x)).re = (ev v A).re + x*(ev v B).re := by
  rw [beam,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]

omit [Fintype X] in
theorem part (ha : A.IsHermitian) (hb : B.IsHermitian) (z : ℂ) (β : ℝ) :
    ((β:ℂ) • beam A B z)ᴴ + (β:ℂ) • beam A B z =
      (2:ℂ) • ((β:ℂ) • beam A B z.re) := by
  simp only [beam,conjTranspose_smul,conjTranspose_add,Complex.star_def,Complex.conj_ofReal,
    ha.eq,hb.eq]
  rw [← smul_add,add_add_add_comm,← add_smul,add_comm (conj z),Complex.add_conj]
  module

def read (φ : Op X →L[ℂ] ℂ) (A B : Op X) (β : ℝ) (z : ℂ) :=
  φ (exp ((β:ℂ) • beam A B z))

theorem read_diff (φ : Op X →L[ℂ] ℂ) (A B : Op X) (β : ℝ) :
    Differentiable ℂ (read φ A B β) := by
  have hh : Differentiable ℂ (exp : Op X → Op X) :=
    fun z => (exp_analytic _).differentiableAt
  exact φ.differentiable.comp (hh.comp
    (show Differentiable ℂ (fun z => (β:ℂ) • beam A B z) by unfold beam; fun_prop))

theorem read_upper (h : Meter φ C) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hβ : 0 ≤ β) (z : ℂ) :
    ‖read φ A B β z‖ ≤ Real.exp (β*top A B z.re + C) := by
  refine (h.upper _).trans (Real.exp_le_exp.mpr (add_le_add ?_ le_rfl))
  have hh := herm ha hb z.re
  rw [top,← peak_scaled hh hβ]
  have hu := herm_scaled hh β
  exact log_bound hu (peak_spec hu).1 (part ha hb _ _)

theorem read_lower (h : Meter φ C) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hβ : 0 ≤ β) (x : ℝ) :
    Real.exp (β*top A B x - C) ≤ ‖read φ A B β x‖ := by
  have hh := herm ha hb x
  rw [top,← peak_scaled hh hβ]
  exact h.lower (herm_scaled hh β)

end XY.Square.Ribbon
