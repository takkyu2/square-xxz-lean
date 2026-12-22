module

public import XXZ.DawnCut

/-!
# A component that crosses a set visits its outer boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {x y : Mark L N}

theorem passes (P : p.Blocks → Prop) (hx : P (loc p x)) (hy : ¬P (loc p y))
    (he : atMark u x = atMark u y) :
    ∃ z, atMark u x = atMark u z ∧ ¬P (loc p z) ∧ ∃ i, P i ∧ Close p i (loc p z) := by
  by_contra hn
  let v : Film L N := fun i a => decide (atMark u x = node u i a ∧ P (zone p i a))
  have hf {i j : Fin N} {a b : Site L} (hd : node u i a = node u j b)
      (hc : Close p (zone p i a) (zone p j b))
      (hh : atMark u x = node u i a ∧ P (zone p i a)) :
      atMark u x = node u j b ∧ P (zone p j b) := by
    have hz := hh.1.trans hd
    exact ⟨hz,Classical.byContradiction fun h => hn ⟨(j,b),hz,h,zone p i a,hh.2,hc⟩⟩
  have hv : Crown.Valid u v := by
    apply valid_cut p
    intro i j a b hd hc
    unfold v
    simp only [decide_eq_decide]
    exact ⟨hf hd hc,hf hd.symm hc.swap⟩
  have hz := (nodes u).mp he v hv
  change decide (atMark u x = atMark u x ∧ P (loc p x)) =
    decide (atMark u x = atMark u y ∧ P (loc p y)) at hz
  simp [hx,hy] at hz

def meet (p : Layout L N) (i j : p.Blocks) :=
  ∃ k, Close p i k ∧ Close p j k

theorem meet_self (p : Layout L N) (i : p.Blocks) : meet p i i :=
  ⟨i,self ..,self ..⟩

theorem meet.symm {i j : p.Blocks} (h : meet p i j) : meet p j i :=
  let ⟨k,a,b⟩ := h
  ⟨k,b,a⟩

end XY.Square.Dawn
