module

public import XXZ.QuayFinish

/-!
# Intermediate crossings and the local stock required at the smallest scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

abbrev Test (L N : ℕ) := Story L N → (Mark L N → Prop) → Mark L N → ℝ

def hit (M : Board L N) (p : Layout L N) (t : ℝ) (u : Story L N) (z : Mark L N) :=
  t ≤ Kite.share p u (M.owner u (loc M.p z)) (loc p z)

def breaks (M : Board L N) (p : Layout L N) (B : ℕ) (a t : ℝ) (F : Test L N)
    (i : p.Blocks) (u : Story L N) :=
  ∃ P, Admissible M u P ∧ ∃ z, loc p z = i ∧ ∃ l, Run M.n B M.r.parity u z l ∧
    Ferry.pass M.r.parity u (fun z => P z ∧ hit M p t u z) z l ∧
      value M.r.parity u z l (F u P) < a*B

def scaleRate (k : ℕ) : ℝ := 100*((k:ℝ)+1)

def missed (M : Board L N) (p : Layout L N) (B : ℕ) (a : ℝ) (F : Test L N) :=
  breaks M p B a (M.m-17*M.e) F

def effort (e : ℝ) := credit e/108

theorem effort_pos (he : 0 < e) : 0 < effort e := by unfold effort credit; positivity

theorem effort_le (he : 0 < e) (he' : e ≤ 1) : effort e ≤ 1 := by
  unfold effort credit; nlinarith

end XY.Square.Keel
