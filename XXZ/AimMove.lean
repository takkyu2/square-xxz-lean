module

public import XXZ.AimStill

/-!
# Complex equality in every moving frame at fixed separation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def turned (l : Road F p) (α : Vecs l) : Vecs l := fun a => Ray.quarter (α a)

theorem rotated_cost (q : Parameters) (v : Wave (Site L)) :
    cost q (Ray.quarter v) = cost q v := by
  rw [cost_eq,quarter_energy,quarter_norm,cost_eq]

theorem fixed (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1)
    (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) :
    Tendsto (fun a => ev (α a) (ladder (l.loc i a) false) - ev (α a) (ladder (l.loc j a) false))
      F (𝓝 0) := by
  have hv : Soft l (turned l α) := by
    constructor
    · simpa only [turned,quarter_norm] using h.size
    simpa only [turned,rotated_cost] using h.zero
  have hw : ∀ᶠ a in F, mass (turned l α a) = 1 := by simpa only [turned,quarter_norm] using hu
  have h₁ := still hv hw ht ha i j
  have h₂ := still h hu ht ha i j
  simp only [Faint.read,turned,quarter_ladder,Bool.false_eq_true,ite_false,Complex.I_mul_im] at h₁
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp h₁).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp h₂).mul_const Complex.I)
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun a => ?_)
  simp only [Function.comp_apply,Faint.read,← Complex.sub_re,← Complex.sub_im,Complex.re_add_im]

def shifted (l : Road F p) (α : Vecs l) (x : Pts l) : Vecs l :=
  fun a => translate (l.L a) (-x a) (α a)

theorem trans_eval (u : Wave (Site L)) (x y : Site L) :
    ev (translate L (-x) u) (ladder y false) = ev u (ladder (x+y) false) := by
  simpa only [translate,pureMoments,relabel_cons,relabel_nil,Equiv.coe_addLeft,wordOp_cons,
    wordOp_nil,mul_one,neg_add_cancel_left] using move_moment (Equiv.addLeft (-x)) u [(x+y,false)]

theorem moving (h : Soft l α) (hu : ∀ᶠ a in F, mass (α a) = 1)
    (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (x : Pts l) (i j : Cell) :
    Tendsto (fun a => ev (α a) (ladder (x a + l.loc i a) false) -
      ev (α a) (ladder (x a + l.loc j a) false)) F (𝓝 0) := by
  have hw (a) : mass (shifted l α x a) = mass (α a) := move_mass _ _
  have hv : Soft l (shifted l α x) := by
    constructor
    · simpa only [hw] using h.size
    simp only [cost_eq,hw]
    simp only [shifted,translate_energy]
    simpa only [cost_eq] using h.zero
  have hz : ∀ᶠ a in F, mass (shifted l α x a) = 1 := by simp only [hw]; exact hu
  simpa only [shifted,trans_eval] using fixed hv hz ht ha i j

end XY.Square.Aim
