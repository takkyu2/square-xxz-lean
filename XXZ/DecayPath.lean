module

public import XXZ.DecayProbe
public import XXZ.DecayHeat

/-!
# Comparison along two lattice paths at positive imaginary time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def loss (t : ℝ) := (1+t)/(2*t)

def field (q : Box t K μ) (u : Wave (Site q.L)) (x : Cell) :=
  (br u (W (project q.L x) *ᵥ q.v)).re

theorem step_bound {q : Box t K (2*K)} (hq : PureField q) (hr : Zone t K) (hk : 0 ≤ K)
    (hp : Even (q.L+3)) {u : Wave (Site q.L)} (hu : (ev u q.H).re ≤ 1)
    (x : Cell) (b : Bool) : field q u x ≤ field q u (x + step b) + loss t := by
  obtain ⟨_,he,hg⟩ := hq
  rw [he] at hu
  rw [field,field,project_add]
  exact test hp hr.pos hk hg hu _ _

def StepCost (q : Box t K μ) (D : ℝ) : Prop :=
  ∀ {u : Wave (Site q.L)}, (ev u q.H).re ≤ 1 → ∀ x : Cell, ∀ b : Bool,
    field q u x ≤ field q u (x + step b) + D

theorem path_bound (hc : StepCost q D) {u : Wave (Site q.L)} (hu : (ev u q.H).re ≤ 1)
    (x : Cell) (b : Bool) (r : ℕ) :
    field q u x ≤ field q u (x + r • step b) + r*D := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith [hc hu (x+r • step b) b]

theorem shift_bound (hq : PureField q) (hr : Zone t K) (hc : StepCost q D)
    (hn : 0 ≤ D) (hs : (L+3:ℝ)^3 ≤ s) (x : Site L) :
    Real.sqrt (L+3:ℝ) * field q (hot q s) 0 ≤
      Real.sqrt (L+3:ℝ) * field q (hot q s) (liftSite L x) + 2*D := by
  have hu := scaled hq hr (by positivity) hs
  have ha := path_bound hc hu 0 false x.1.val
  have hb := path_bound hc hu (x.1.val • step false) true x.2.val
  have he : x.1.val • step false + x.2.val • step true = liftSite L x := by
    ext <;> simp [step,liftSite]
  rw [zero_add] at ha
  rw [he] at hb
  have hl : (x.1.val:ℝ) + x.2.val ≤ 2*(L+3:ℝ) := by
    have hx := ZMod.val_lt x.1
    have hy := ZMod.val_lt x.2
    exact_mod_cast (show x.1.val + x.2.val ≤ 2*(L+3) by omega)
  simp only [field,smul_br,Complex.conj_ofReal,Complex.re_ofReal_mul] at ha hb
  unfold field
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L+3:ℝ))
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hl hn]

end XY.Square.Decay
