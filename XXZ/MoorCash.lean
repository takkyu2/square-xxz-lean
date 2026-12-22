module

public import XXZ.MoorGrow

/-!
# The remaining comparison of the weights at a fixed scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable {G D l : ℕ} {e m : ℝ}

def room (B G : ℕ) := 1/(4*(B:ℝ)^16*G)

def extra (B G : ℕ) (β : ℝ) (L : ℕ) := (G:ℝ)*(B^16*B:ℕ)*(β*volume L)

structure Bench (M : Board L N) (B G D : ℕ) : Prop extends
    Kit M B (G*D) (room B G) where
  long : 10*B ≤ L+3
  slack : M.mesh*extra B G M.β L ≤ room B G

def cash (B : ℕ) [NeZero B] (G : ℕ) [NeZero G] (y : ℝ) :=
  ∀ {L N : ℕ} [NeZero N] {M : Board L N} {D : ℕ} [NeZero D]
    (k : Bench M B G D) {p : Layout L N} (hp : Sleet.Fits p M.n B)
    {j : ℕ} (_ : Reef.Tower j p M.p),
    Keel.Rebate M (charge (k.frame hp) M B (room B G)) y

def recover :=
  ∀ B : ℕ, ∀ [NeZero B], 64 ≤ B → ∃ G, ∃ _ : NeZero G, ∃ y, 0 < y ∧ cash B G y

instance radius_ne (l : ℕ) : NeZero (Wake.radius l 0) := ⟨by unfold Wake.radius; positivity⟩

theorem core [NeZero G] [NeZero D] (k : Bench M (Wake.radius l 0) G D)
    (hc : cash (Wake.radius l 0) G y) : Wake.core M l y := by
  intro p hp j t
  exact ⟨_,positive _ _ _ _ ,hc k hp t,shortfall k.toKit hp⟩

end XY.Square.Moor
