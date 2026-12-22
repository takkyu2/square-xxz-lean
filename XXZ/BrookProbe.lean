module

public import XXZ.BrookBudget

/-!
# From real gradients to an exponential test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {A : Mark L N → Prop} {f : Mark L N → α} {r : Story L N → ℝ}

omit [NeZero N] in
theorem range_on (ha : 0 ≤ a) (hh : ∀ i x, |Q i x| ≤ a)
    (hz : ∀ i x, ¬A (i,x) → Q i x = 0) (i : Fin N) :
    RangeOn (support A i) a (bonds (Q i)) := by
  intro e
  by_cases hx : e ∈ support A i
  · rw [ite_eq_left hx,bonds]
    split
    · exact hh i _
    rwa [abs_zero]
  have he := hz i e.1 (fun he => hx (active A he (.inl rfl)))
  simp [bonds,hx,he]

omit [NeZero N] in
theorem range_bond (hh : ∀ i e, |H i e| ≤ a)
    (hz : ∀ i (e : Edge L), ¬A (i,e.1) → ¬A (i,tip e) → H i e = 0) (i : Fin N) :
    RangeOn (support A i) a (H i) := by
  intro e
  split
  · exact hh i e
  rename_i hx
  rw [hz i e (fun he => hx (active A he (.inl rfl)))
    (fun he => hx (active A he (.inr rfl))),abs_zero]

theorem use_test (hs : Sound ho (1/2) (1+d) β a N) (hd : 0 ≤ d) (hb : 0 < β)
    (h : Yields A f ho a Q H (dt N*β) r) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (bill A f (dt N*β) a d) r :=
  (Pier.measure ho _ _ _ hs h.1 h.2.1 h.2.2).raise (Crown.moment_pos ..).le
    (cost_le A f hd (dtpos hb N).le a)

end XY.Square.Brook
