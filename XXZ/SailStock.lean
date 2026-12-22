module

public import XXZ.SailPool

/-!
# Local supplies and the entropy cost of locating a set of changed loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

structure Stock (M : Board L N) where
  q : Layout L N
  R : ℕ
  hr : R ≤ M.B
  pos : 0 < R
  wide : Wide L N M.n M.R
  order : M.B ≤ M.R
  fit : Sleet.Fits q M.n R
  divides : R ∣ M.R
  up : q.Blocks → M.r.Blocks
  atMark : ∀ z, up (loc q z) = loc M.r z
  bad : Story L N → Finset q.Blocks
  F : Story L N → (Mark L N → Prop) → Mark L N → ℝ
  nn : ∀ u P z, 0 ≤ F u P z

namespace Stock
variable (D : Stock M)

def defects (W : Finset M.r.Blocks) (u : Story L N) :=
  (D.bad u).filter (fun i => D.up i ∈ W)

def earn (u : Story L N) (T : Finset (Brook.Loop u)) (I : Finset M.p.Blocks) :=
  ∑ z, D.F u (pool M u T I) z

def Frequent (x C : ℝ) :=
  ∀ W : Finset M.r.Blocks, Sleet.Cost M.weight M.norm (C*W.card)
    (fun u => x*M.d*((D.R:ℝ)^3*(D.defects W u).card))

def Passage (a : ℝ) :=
  ∀ u P, Admissible M u P →
    Ferry.Supply M.n D.R M.r.parity u P (Ferry.red D.q (D.bad u)) a (D.F u P)

def Recovery (y : ℝ) :=
  ∀ (E : Story L N → Prop) (I : Finset M.p.Blocks)
    (T : ∀ u : Story L N, Finset (Brook.Loop u))
    (Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))),
    (∀ u, E u → Room M u (T u) I) →
    (∀ u, E u → ∀ v T', Possible M u (T u) v T' → T' ∈ Y v) →
    event (fun u => M.weight u * Real.exp (y*M.d*D.earn u (T u) I)) E ≤
      ∑ v, M.weight v * (Y v).card

end Stock

end XY.Square.Sail
