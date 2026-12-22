module

public import XXZ.FaintCommuting

/-!
# At saturation each compressed ladder acts as a scalar on the extremizing vector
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

theorem br_ladder (v w : Wave X) (x : X) :
    br v (ladder x true *ᵥ w) = br (ladder x false *ᵥ v) w := by
  rw [br_adj,ladder_adj,Bool.not_false]

theorem Bloom.skew (h : Bloom l α) (ht : 0 < p.1) (hm : 0 < half p)
    (hb : Soft l β) (hr : ∀ᶠ i in F, Upper.Plain (β i)) (x : Cell) :
    Tendsto (fun i => (br (β i) (ladder (l.loc x i) false *ᵥ α i)).re -
      (br (α i) (ladder (l.loc x i) false *ᵥ β i)).re) F (𝓝 0) := by
  have he := h.soft.mix hb ht h.unit h.real hr x
  have ht' : Small l.next (fun i => β i.2) := (hb.pull (first F)).small
  have hx := real_limit ((h.insert ht (l.loc x)).pair ht')
  have hy := real_limit ((ht'.map (A₁:=fun i => ladder (l.loc x i.2) false)
    (D:=1) (Eventually.of_forall fun _ => ladder_op_norm ..)).pair (h.concentrate ht).1)
  simp only [br_ladder] at he
  simp only [sub_br,smul_br,Complex.sub_re,Complex.conj_ofReal,Complex.re_ofReal_mul,
    br_adj (l.mean _)ᴴ,conjTranspose_conjTranspose,Complex.zero_re] at hx
  simp only [br_sub,br_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.zero_re] at hy
  have hh := ((he.sub hx).add hy).div_const (half p)
  rw [sub_zero,add_zero,zero_div] at hh
  apply out
  refine hh.congr fun i => ?_
  rw [br_re_flip (β i.2),br_re_flip (α i.2)]
  field_simp
  ring

theorem Bloom.scalar (h : Bloom l α) (ht : 0 < p.1) (hm : 0 < half p)
    (hb : Soft l β) (hr : ∀ᶠ i in F, Upper.Plain (β i)) (x : Cell) :
    Tendsto (fun i => (br (β i) (ladder (l.loc x i) false *ᵥ α i)).re -
      half p * (br (β i) (α i)).re) F (𝓝 0) := by
  have hh := ((h.skew ht hm hb hr x).sub ((h.full x).stationary ht hb)).div_const 2
  rw [sub_zero,zero_div] at hh
  refine hh.congr fun i => ?_
  dsimp only [derivative,half]
  rw [br_re_flip (β i) (α i)]
  ring

end XY.Square.Faint
