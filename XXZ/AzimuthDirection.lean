module

public import XXZ.AzimuthSkew

/-!
# Positive radial overlap excludes opposite directions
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

theorem len_contract (ha : ‖A‖ ≤ 1) (v : Wave X) : len (A *ᵥ v) ≤ len v :=
  (len_mul ha le_rfl).trans_eq (one_mul _)

theorem len_real (v w : Wave X) : (br v w).re ≤ len v*len w :=
  (Complex.re_le_norm _).trans (Time.bound ..)

theorem plus_dir (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hv : mass v = 1) :
    len (A *ᵥ v + B *ᵥ v)^2 ≤ 2*len ((1 + Aᴴ*B) *ᵥ v) := by
  have hx := len_real v ((1 + Aᴴ*B) *ᵥ v)
  rw [len_unit hv,one_mul,add_mulVec,one_mulVec,br_add,br_self,hv,Complex.add_re,
    Complex.ofReal_re,show br v ((Aᴴ * B) *ᵥ v) = br (A *ᵥ v) (B *ᵥ v) from (br_mul ..).symm] at hx
  rw [len_sq,add_mulVec,one_mulVec]
  have ht := congrArg Complex.re (br_self (A *ᵥ v + B *ᵥ v))
  rw [add_br,br_add,br_add,br_self,br_self,Complex.add_re,Complex.add_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re,br_re_flip (B *ᵥ v)] at ht
  linarith only [ht,hx,matrix_le hv.le ha,matrix_le hv.le hb]

theorem minus_dir (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hv : mass v = 1) :
    len ((A-B) *ᵥ v)^2 ≤ 2*len ((1 - Aᴴ*B) *ᵥ v) := by
  have h := plus_dir ha (show ‖-B‖ ≤ 1 by rwa [norm_neg]) hv
  rwa [mul_neg,neg_mulVec,← sub_eq_add_neg,← sub_eq_add_neg,← sub_mulVec] at h

structure Close (A B : Op X) (v : Wave X) (a : ℝ) : Prop where
  pos : 0 < a
  left : a ≤ mass (A *ᵥ v)
  right : a ≤ mass (B *ᵥ v)
  near : len ((A-B) *ᵥ v) ≤ a

theorem Close.same (d : Close A B v a) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hv : mass v = 1) (n m : ℕ) :
    a^2 ≤ 2*len ((1 + (unit A n)ᴴ*unit B m) *ᵥ v) := by
  apply le_trans _ (plus_dir (unit_le ha n) (unit_le hb m) hv)
  apply pow_le_pow_left₀ d.pos.le
  have hy := len_real (unit A n *ᵥ v + unit B m *ᵥ v) (B *ᵥ v)
  have hx := len_real (unit A n *ᵥ v) ((A-B) *ᵥ v)
  have h₁ := (len_contract (unit_le ha n) v).trans_eq (len_unit hv)
  have h₂ := (len_contract hb v).trans_eq (len_unit hv)
  have h₃ := hx.trans ((mul_le_of_le_one_left (len_nn _) h₁).trans d.near)
  have h₄ := hy.trans (mul_le_of_le_one_right (len_nn _) h₂)
  rw [sub_mulVec,br_sub,Complex.sub_re] at h₃
  rw [add_br,Complex.add_re] at h₄
  linarith only [h₃,h₄,d.left,d.right,forward ha v n,forward hb v m]

end XY.Square.Azimuth
