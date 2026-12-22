module

public import XXZ.PrismBase

/-!
# Quarter turns preserve the half-filled ground ray at every positive anisotropy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

def Parallel (U : Op (Site w.L)) :=
  Permutes U ∧ ∀ i, act U (Dots.spin i .z) = Dots.spin i .z

variable {U : Op (Site w.L)}

def H (w : World) (d : ℝ) := hamiltonian w.t (2*w.t*d) (2*(2*w.t*d)) w.L

theorem actual (w : World) : H w (ratio w) = hamiltonian w.t w.K (2*w.K) w.L := by
  rw [H,ratio_mul]

theorem parallel_H (hu : Parallel (w:=w) U) (d) : act U (H w d) = H w d := by
  simp only [H,box_eq,act_sum,indexed,uniform_bond w.hl,act_smul,act_sub,hu.1.1.one,
    aniso,act_add,hu.1.2,zz,hu.1.1.act_mul,hu.2]

theorem post_ground (hu : Parallel (w:=w) U) :
    Ground w.t w.K (2*w.K) w.L (U *ᵥ w.ψ) := by
  have he := parallel_H hu (ratio w)
  rw [actual] at he
  refine ⟨(act_norm hu.1.1 w.ψ).trans w.hg.1,fun v hv => ?_⟩
  rw [energy,ev_post,show Uᴴ * _ * U = _ from he]
  exact w.hg.2 _ hv

theorem parallel_ev (hu : Parallel (w:=w) U) (A) : ev w.ψ (act U A) = ev w.ψ A :=
  (ev_post ..).symm.trans (Poles.unique w.hl w.ht w.hk w.hg (post_ground hu) A)

def gen (w : World) (d : ℝ) (A : Op (Site w.L)) :=
  (w.t:ℂ)⁻¹ • adOp (H w d) A

def wave (w : World) (d : ℝ) (p : Cell) (c : Dye) : ℕ → Op (Site w.L)
  | 0 => Complex.I • ink w p c
  | n+1 => gen w d (wave w d p c n)

theorem iso_wave (w : World) (p c n) : wave w 1 p c n = Spins.wave w p c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wave,ih,Spins.wave,gen,H,mul_one]; rfl

def sample (w : World) (d : ℝ) (p : Cell) (n m : ℕ) (c : Dye) :=
  (ev w.ψ ((wave w d 0 c n)ᴴ * wave w d p c m)).re

theorem act_adj (U B : Op (Site L)) : act U (Bᴴ) = (act U B)ᴴ := by
  simp only [act,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]

theorem rotate_sample (w : World) (d p n m) :
    sample w d p n m .x = sample w d p n m .y := by
  obtain ⟨U,hu,hx,_,hz⟩ := turnXY w.L
  have hp : Parallel (w:=w) U := ⟨hu,hz⟩
  have he (p n) : act U (wave w d p .x n) = wave w d p .y n := by
    induction n with
    | zero => rw [wave,wave,act_smul,ink,hx]
    | succ n ih =>
      rw [wave,wave,gen,gen,act_smul,adOp,adOp,act_sub,hu.1.act_mul,hu.1.act_mul,
        parallel_H hp,ih]
  rw [sample,← parallel_ev hp,hu.1.act_mul,act_adj,he,he]
  rfl

theorem iso_sample (w : World) (p n m c) :
    sample w 1 p n m c = Spins.pieceCost w p n m c := by
  rw [sample,iso_wave,iso_wave]
  rfl

end XY.Square.Dots.Prism
