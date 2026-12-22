module

public import XXZ.ReefPick

/-!
# A labeled cube with no internal jump is constant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N} {h : Split p q}

theorem first_bit {x y : Facet.Partition N} (h : narrow x y) (i : Fin y.count) :
    h.down i 1 = h.down i 0 + 1 := slot_step h.tray i 0 (Nat.lt_succ_self 1)

variable (h : Split p q) (f : p.Blocks → α) (i : q.Blocks)

def Flat := ∀ b : Bit, ∀ d : Dir, bit b d = 0 →
  f (h.down i b) = f (h.down i b + arrow p d)

theorem constant (hf : Flat h f i) (j : Bit) :
    f (h.down i (0,0,0)) = f (h.down i j) := by
  rcases j with ⟨t,x,y⟩
  have ht : f (h.down i (0,0,0)) = f (h.down i (t,0,0)) := by
    fin_cases t
    · rfl
    simpa [Split.down,arrow,first_bit] using hf (0,0,0) none rfl
  have hx : f (h.down i (t,0,0)) = f (h.down i (t,x,0)) := by
    fin_cases x
    · rfl
    simpa [Split.down,arrow,first_bit] using hf (t,0,0) (some false) rfl
  refine ht.trans (hx.trans ?_)
  fin_cases y
  · rfl
  simpa [Split.down,arrow,first_bit] using hf (t,x,0) (some true) rfl

end XY.Square.Reef
