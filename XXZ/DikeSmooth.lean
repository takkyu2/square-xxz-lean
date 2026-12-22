module

public import XXZ.DikeMotion

/-!
# No nonzero horizontal increment encounters a change of label
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (S : Finset p.Blocks) [NeZero n]

theorem flat (hp : Sleet.Fits p n (8*r)) {j k : Fin N} (h : Region.near j k)
    (hx : incident e x) (a : ℝ) {b : Bool} (hz : label p S (zone p j x) = some b) :
    field p S n r a k e.1 = field p S n r a k (tip e) :=
  (fixed p S n r hp (z:=(j,x)) hz (pair_near h hx (.inl rfl)) a).trans
    (fixed p S n r hp (z:=(j,x)) hz (pair_near h hx (.inr rfl)) a).symm

theorem same (hp : Sleet.Fits p n (8*r)) {j k : Fin N} (h : Region.near j k)
    (a : ℝ) (he : field p S n r a k e.1 ≠ field p S n r a k (tip e)) :
    label p S (zone p j e.1) = label p S (zone p j (tip e)) := by
  have h₁ (x) (hx : incident e x) : label p S (zone p j x) = none := by
    cases hz : label p S (zone p j x) with
    | none => rfl
    | some b => exact (he (flat S hp h hx a hz)).elim
  rw [h₁ _ (.inl rfl),h₁ _ (.inr rfl)]

theorem lift (hp : Sleet.Fits p n (8*r)) {b : Bool} (a : ℝ)
    (hz : label p S (zone p i x) = some b) :
    field p S n r a i x = (if b then a*r else 0) ∧
    field p S n r a (i+1) x = (if b then a*r else 0) :=
  ⟨fixed p S n r hp (z:=(i,x)) hz (nearby (j:=i) (.inl rfl) x) a,
    fixed p S n r hp (z:=(i,x)) hz (nearby (j:=i+1) (.inr (.inl rfl)) x) a⟩

end XY.Square.Dike
