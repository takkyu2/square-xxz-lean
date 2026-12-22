module

public import XXZ.QuayFlag

/-!
# Transporting the component of a clean fine block down the tower
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

def lower (M : Board L N) (j : ℕ) := M.m-17*M.e+16*tol M.e j

theorem subtract (M : Board L N) (j : ℕ) :
    lower M (j+1) = lower M j - tol M.e j := by
  unfold lower tol
  rw [pow_succ]
  ring

def holds (M : Board L N) (p : Layout L N) (P : p.Blocks → Story L N → Prop)
    (a : ℝ) :=
  ∀ u z, ¬P (loc p z) u → ¬M.trouble u (loc M.p z) →
    a ≤ Kite.share p u (M.owner u (loc M.p z)) (loc p z)

def Paid (M : Board L N) (B j : ℕ) (P : p.Blocks → Story L N → Prop) :=
  Priced M.weight M.norm (tiny M.k) (Dawn.slope (credit M.e) (2^j)*(M.d*B^3)) P

def base (M : Board L N) (_ : M.p.Blocks) (_ : Story L N) := False

theorem start (M : Board L N) :
    holds M M.p (base M) (lower M 0) ∧ Paid (p:=M.p) M M.B 0 (base M) := by
  constructor
  · intro u z _ hh
    have ht := (abs_le.mp (Ice.share_control M.scene.fine u (loc M.p z) hh).1).1
    change _ ≤ Facet.fraction (M.p.assignment u (loc M.p z)) (Ice.chosen M.n M.B M.e M.p u (loc M.p z))
    unfold lower tol
    rw [pow_zero]
    linarith
  intro S
  have he (u : Story L N) : count (base M) S u = 0 := by
    rw [count,card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hi => (mem_filter.mp hi).2
  simp only [Sleet.Cost,he,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
  exact M.total.trans (le_mul_of_one_le_right M.hz
    (Real.one_le_exp_iff.mpr (by unfold tiny; positivity)))

end XY.Square.Quay
