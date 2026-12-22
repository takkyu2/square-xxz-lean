module

public import XXZ.BrookWall

/-!
# A sufficient local certificate for counting all traversals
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

variable (A : Mark L N → Prop) (T : Mark L N → Option Bool)
    (P : Fin N → Site L → ℝ)

structure Ramp (A : Mark L N → Prop) (T : Mark L N → Option Bool) (P : Fin N → Site L → ℝ) (δ a c : ℝ) : Prop where
  dimer : ∀ i, Dimer (P i)
  vert : ∀ i x, |P i x - P (i+1) x| ≤ a*δ
  side : ∀ i (e : Edge L), |P i e.1 - P i (tip e)| ≤ a
  pair : ∀ i (e : Edge L), ¬A (i,e.1) → ¬A (i,tip e) →
    ∃ b, T (i,e.1) = some b ∧ T (i,tip e) = some b
  rest : ∀ i x, ¬A (i,x) → P i x = P (i+1) x
  flat : ∀ i (e : Edge L), ¬A (i,e.1) → ¬A (i,tip e) → P (i+1) e.1 = P (i+1) (tip e)
  sync : ∀ i (e : Edge L), P (i+1) e.1 ≠ P (i+1) (tip e) →
    T (i,e.1) = T (i,tip e) ∧ T (i+1,e.1) = T (i+1,tip e)
  values : ∀ i x b, T (i,x) = some b →
    P i x = (if b then c else 0) ∧ P (i+1) x = (if b then c else 0)

def rise (δ : ℝ) (i : Fin N) (x : Site L) := (P i x - P (i+1) x)/δ
def slope (i : Fin N) (e : Edge L) := P (i+1) e.1 - P (i+1) (tip e)

theorem lift (h : Ramp A T P δ a c) (ha : 0 ≤ a) (hd : 0 < δ) (i : Fin N) :
    RangeOn (support A i) a (bonds (rise P δ i)) := by
  refine range_on ha (fun i x => ?_) (fun i x hx => ?_) i
  · rw [rise,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact h.vert i x
  simp only [rise,h.rest i x hx,sub_self,zero_div]

theorem slip (h : Ramp A T P δ a c) (i : Fin N) :
    RangeOn (support A i) a (slope P i) :=
  range_bond (H:=slope P) (fun i e => h.side (i+1) e)
    (fun i e h₁ h₂ => sub_eq_zero.mpr (h.flat i e h₁ h₂)) i

end XY.Square.Brook
