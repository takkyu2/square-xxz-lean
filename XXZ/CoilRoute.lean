module

public import XXZ.RidgeRange

/-!
# The directed permutation of vertical strands at a paired turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Coil

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Ridge

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)

/-- The marked vertical strand entering a transition from the positive direction. -/
def enter (i : Fin N) (x : Site L) : Mark L N :=
  (if shade ho x = 0 then i else i+1,x)

/-- The vertical strand leaving a transition on the given site. -/
def leave (i : Fin N) (x : Site L) : Mark L N :=
  (if shade ho x = 0 then i+1 else i,x)

def input (L N : ℕ) [NeZero N] (ho : 2 ∣ L+3) : Equiv.Perm (Mark L N) where
  toFun z := enter ho z.1 z.2
  invFun z := (if shade ho z.2 = 0 then z.1 else z.1-1,z.2)
  left_inv z := by simp [enter]; split <;> simp_all
  right_inv z := by simp [enter]; split <;> simp_all

def output (L N : ℕ) [NeZero N] (ho : 2 ∣ L+3) : Equiv.Perm (Mark L N) where
  toFun z := leave ho z.1 z.2
  invFun z := (if shade ho z.2 = 0 then z.1-1 else z.1,z.2)
  left_inv z := by simp [leave]; split <;> simp_all
  right_inv z := by simp [leave]; split <;> simp_all

def across : Letter L → Equiv.Perm (Site L)
  | some (e,true) => Equiv.swap e.1 (tip e)
  | _ => Equiv.refl _

def scatter (u : Story L N) : Equiv.Perm (Mark L N) where
  toFun z := (z.1,across (u z.1) z.2)
  invFun z := (z.1,(across (u z.1)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def forward (u : Story L N) : Equiv.Perm (Mark L N) :=
  (input L N ho).symm.trans ((scatter u).trans (output L N ho))

theorem forward_at (u : Story L N) (i : Fin N) (x : Site L) :
    forward ho u (enter ho i x) = leave ho i (across (u i) x) := by
  change forward ho u (input L N ho (i,x)) = _
  rw [forward,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end XY.Square.Coil
