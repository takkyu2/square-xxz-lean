module

public import XXZ.HullGain

/-!
# Using a single flipped color to detect a change in component frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : Type} [Fintype D] {F : I → Y → X} {m e : ℝ}

def gap (F : I → Y → X) (f : X → Bool) (i : I) :=
  magnet (f ∘ F i) - magnet f

def fails (F : I → Y → X) (a : ℝ) (f : X → Bool) := ∃ i, a < |gap F f i|

def moved (F : I → Y → X) (a : ℝ) (h : X → D) :=
  ∃ i r, a < |Facet.fraction (h ∘ F i) r - Facet.fraction h r|

omit [Fintype I] [Fintype D] in
theorem split (h : X → D) (i : I) (r : D)
    (he : a < |Facet.fraction (h ∘ F i) r - Facet.fraction h r|) (f : D → Bool) :
    fails F a (f ∘ h) ∨ fails F a (Facet.toggle r f ∘ h) := by
  by_contra! hn
  have hd : gap F (f ∘ h) i - gap F (Facet.toggle r f ∘ h) i =
      2*Facet.val (f r)*(Facet.fraction (h ∘ F i) r - Facet.fraction h r) := by
    unfold gap
    rw [mul_sub,← magnet_toggle,← magnet_toggle]
    simp only [Function.comp_assoc]
    ring
  have hg := abs_sub (gap F (f ∘ h) i) (gap F (Facet.toggle r f ∘ h) i)
  have hv : |Facet.val (f r)| = 1 := by cases hh : f r <;> norm_num [Facet.val]
  rw [hd,abs_mul,abs_mul,hv,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hg
  linarith only [he,hg,le_of_not_gt (fun hx => hn.1 ⟨i,hx⟩ : ¬ a < |gap F (f ∘ h) i|),
    le_of_not_gt (fun hx => hn.2 ⟨i,hx⟩ : ¬ a < |gap F (Facet.toggle r f ∘ h) i|)]

end XY.Square.Kite
