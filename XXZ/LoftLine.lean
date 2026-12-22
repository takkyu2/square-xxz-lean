module

public import XXZ.LoftPlot

/-!
# Axis walks with arbitrary allowed sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Loft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Helm

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

variable {o : Site L} {i j k l m : ℕ}
open scoped Fin.CommRing

theorem east (o : Site L) (i j : ℕ) : ends (pt o i j,false) (pt o i j) (pt o (i+1) j) := by
  left; refine ⟨rfl,?_⟩
  apply Prod.ext <;> simp [tip,pt,project,step,Tide.slide,add_smul] <;> first | exact add_assoc _ _ _ | exact add_zero _

theorem north (o : Site L) (i j : ℕ) : ends (pt o i j,true) (pt o i j) (pt o i (j+1)) := by
  left; refine ⟨rfl,?_⟩
  apply Prod.ext <;> simp [tip,pt,project,step,Tide.slide,add_smul] <;> first | exact add_assoc _ _ _ | exact add_zero _

theorem line {f : ℕ → Site L} (h : ∀ i, ∃ e, ends e (f i) (f (i+1)))
    (hi : i ≤ j) (hj : j ≤ n) (hf : ∀ k, i ≤ k → k ≤ j → f k ∈ X) :
    Helm.Walk X (f i) (f j) n := by
  induction j,hi using Nat.le_induction generalizing n with
  | base => exact .stop (hf _ le_rfl le_rfl)
  | succ j hij ih =>
    obtain ⟨e,he⟩ := h j
    have hw := ih (n:=j) le_rfl (fun k h₁ h₂ => hf k h₁ (by omega))
    exact (hw.join (.step hw.right he (.stop (n:=0) (hf _ (by omega) le_rfl)))).mono hj

theorem row (hi : i ≤ k) (hk : k ≤ n)
    (hf : ∀ l, i ≤ l → l ≤ k → pt o l j ∈ X) :
    Helm.Walk X (pt o i j) (pt o k j) n :=
  line (f:=fun l => pt o l j) (fun _ => ⟨_,east ..⟩) hi hk hf

theorem col (hj : j ≤ k) (hk : k ≤ n)
    (hf : ∀ l, j ≤ l → l ≤ k → pt o i l ∈ X) :
    Helm.Walk X (pt o i j) (pt o i k) n :=
  line (f:=fun l => pt o i l) (fun _ => ⟨_,north ..⟩) hj hk hf

end XY.Square.Loft
