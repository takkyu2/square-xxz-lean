module

public import XXZ.AimWeight
public import XXZ.AimPair

/-!
# A strip for inhomogeneous pins after subtracting the ground energy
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
variable {P : Marks X} {J : Marks (Site L)}

def Marks.scatter (P : Marks X) := ∑ k ∈ range P.n, (weight k:ℂ) • W (P.point k)
def Marks.bias (P : Marks X) := P.scatter + (W P.left + W P.right)
def Marks.diff (P : Marks X) := pair P.left P.right
def Marks.offset (J : Marks (Site L)) (q : Parameters) (r : ℝ) :=
  (r:ℂ) • gen q L + J.bias

theorem scatter_good (P : Marks X) : P.scatter.IsHermitian ∧ Pin.Ready P.scatter := by
  suffices ∀ n : ℕ, (∑ k ∈ range n, (weight k:ℂ) • W (P.point k)).IsHermitian ∧
      Pin.Ready (∑ k ∈ range n, (weight k:ℂ) • W (P.point k)) from this _
  intro n
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    have hh := (probe_W P.left).scale (le_refl (0:ℝ))
    simp only [Complex.ofReal_zero,zero_smul] at hh
    exact ⟨hh.herm,hh.plain⟩
  | succ n ih =>
    rw [sum_range_succ]
    have hh := (probe_W (P.point n)).scale (weight_pos n).le
    exact ⟨ih.1.add hh.herm,ih.2.add hh.plain⟩

theorem lane (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) :
    Lane Ribbon.band (J.offset q r) J.diff := by
  have ht := gen_base hq L
  have h := scatter_good J
  rw [Marks.offset,Marks.bias,← add_assoc]
  apply joint ((herm_scaled ht.herm _).add h.1)
  rw [Complex.coe_smul]
  exact (ht.ready.scale hr).add h.2

def Marks.delta (P : Marks X) (v : Wave X) := shade v P.left - shade v P.right

theorem bias_eval (P : Marks X) (v : Wave X) :
    (ev v P.bias).re = P.stack (light (Ray.quarter v)) := by
  simp only [Marks.bias,Marks.stack,Marks.scatter,ev_add,ev_sum,ev_smul,
    Complex.re_sum,Complex.add_re,Complex.re_ofReal_mul,w_light]

theorem diff_eval (P : Marks X) (v : Wave X) :
    (ev v P.diff).re = P.delta (Ray.quarter v) := by
  rw [Marks.diff,pair,ev_sub,Complex.sub_re,x_shade,x_shade,Marks.delta]

end XY.Square.Aim
