module

public import XXZ.AzimuthReturn

/-!
# Stability of the polynomial direction at two different depths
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

structure Limits (n m N : ℕ) (C δ s r a b : ℝ) : Prop where
  left : n ≤ N
  right : m ≤ N
  positive : 0 < r
  unit : r ≤ 1
  floor : 4*r ≤ a
  leftError : down n ≤ r^16
  rightError : down m ≤ r^16
  mixed : 2^(n+m)*b + 2^(18*N+8)*δ ≤ r^4
  cost : 2^(6*(4*N+2))*δ*C ≤ r^8*s

theorem System.across (d : System S₀ H C δ) (ha : S₀ A) (hb : S₀ B)
    (hl : ‖A‖ ≤ 1) (hr : ‖B‖ ≤ 1) (hv : Strand.Base H v) (hs : 0 ≤ s)
    (ht : ∀ w, mass w = 1 → (ev w H).re ≤ s → Close A B w a)
    (hI : len (flux A B *ᵥ v) ≤ b) (h : Limits n m N C δ s r a b) :
    len ((unit A n-unit B m) *ᵥ v) ≤ 2*r := by
  have h₀ := h.positive
  have hd := d.scale
  have hc (P : Op X) (hP : Piece S₀ (4*N+2) P) (hw : r^4 < len (P *ᵥ v)) :
      Close A B (rescale (P *ᵥ v)) a := by
    have hm := normed_mass ((pow_pos h₀ 4).trans hw)
    apply ht _ (rescale_ok hm)
    rw [rescale,ev_scale,Complex.smul_re,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,inv_pow,Real.sq_sqrt hm.le,inv_mul_le_iff₀ hm]
    apply ((d.cost hv hP).trans h.cost).trans
    apply mul_le_mul_of_nonneg_right _ hs
    rw [← len_sq,show r^8 = (r^4)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) hw.le _
  have hA := (units d.adj ha hl n).inc (Nat.mul_le_mul_left 4 h.left)
  have hB := (units d.adj hb hr m).inc (Nat.mul_le_mul_left 4 h.right)
  have hu := unit_le hl n
  have hw := unit_le hr m
  have hu' : ‖unit A n‖ ≤ 2 := hu.trans (by norm_num)
  have hw' : ‖unit B m‖ ≤ 2 := hw.trans (by norm_num)
  have hr' : r ≤ a := by linarith only [h.floor,h₀]
  have h₁ := discarded hl hv.unit h₀ h.leftError h.unit hr'
    (fun h' => (hc _ (hA.error d.adj hu) h').left)
  have h₂ := discarded hr hv.unit h₀ h.rightError h.unit hr'
    (fun h' => (hc _ (hB.error d.adj hw) h').right)
  have hI' := ((d.move_both hv.unit ha hb hl hr h.left h.right).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hI (by positivity)) _)).trans h.mixed
  have he : 4^(4*N)*(4^(4*N+1)*δ) ≤ r^4 := by
    apply le_trans _ ((le_add_of_nonneg_left (mul_nonneg (by positivity)
      ((len_nn _).trans hI))).trans h.mixed)
    rw [← mul_assoc,← pow_add,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hd
  have h₃ := (d.comm hA (Piece.prod (adj_le hw') hw' (hB.star d.adj) hB)).trans he
  have h₄ := (d.comm (hB.star d.adj) (hB.inc (Nat.le_succ _))).trans he
  have hD := (Piece.one _).minus (Piece.prod (adj_le hu') hw' (hA.star d.adj) hB)
  exact alignment hl hr hv.unit h₀ h.unit h.floor (hc _ hD)
    (return_le hu hw hv.unit h₁ h₂ h₃ h₄ hI')

end XY.Square.Azimuth
