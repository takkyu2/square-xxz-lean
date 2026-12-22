module

public import XXZ.RidgeShift

/-!
# Competition between the field and the frequency of large connected sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ridge

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Sun

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {r : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

open Tracks

variable {D : X → Finset I} {σ : I → Y → I} {m : ℕ}

def Control (w : X → ℝ) (Z a : ℝ) (σ : I → Y → I) (m : ℕ)
    (D : X → Finset I) (f : X → ℝ) :=
  (∀ G, Limit w Z (fun x => chunks σ (D x) m = G)
    (fun x => 2*f x - a*Tracks.mass G))

def dues (Y : Type) [Fintype Y] (a : ℝ) := 2*tax Y + a

theorem charge (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (hg : RouteSym σ) (hd : Rare w Z (dues Y a) (fun i x => i ∈ D x))
    (hc : Control w Z a σ m D f) {F : X → ℝ}
    (hf : ∀ x, F x ≤ w x * Real.exp (f x)) :
    ∑ x, F x ≤ Z * Real.exp (Fintype.card I * (2*Real.exp (-(m:ℝ)))) := by
  apply distribute (g:=σ) (D:=D) _ hz
  intro G _
  have he := plain (group_rare hg hw hz hd m G)
  have hx := he.mix (hc G) hw (show 0 ≤ 1/2 by norm_num)
    (show 0 ≤ 1/2 by norm_num) (by norm_num)
  refine hx.to_bound (a:=-(tax Y * Tracks.mass G)) fun x _ => ?_
  refine (hf x).trans (le_of_eq ?_)
  unfold dues
  congr 2
  ring

end XY.Square.Ridge
