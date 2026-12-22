module

public import XXZ.CordLink

/-!
# A component disjoint from all marked loops survives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

def restrictTo (u : Story L N) (r : Component u) (f : Film L N) : Film L N :=
  fun i x => if node u i x = r then f i x else false

theorem preserve {r : Component u} (h : loose u T f)
    (ha : ∀ l ∈ T, Region.parent u l ≠ r) : Crown.Valid u (restrictTo u r f) := by
  apply valid
  · let c := (colors (Region.turns u)).symm ⟨f,h.1⟩
    let w := fun l => if Region.parent u l = r then c l else false
    have he : restrictTo u r f = Crown.color (Region.turns u) w := by
      funext i x
      change (if node u i x = r then f i x else false) =
        (if Region.parent u (loopAt u (i,x)) = r then f i x else false)
      rfl
    rw [he];exact valid_color _ w
  intro i e he
  rw [restrictTo,restrictTo,links he]
  by_cases hx : node u i (tip e) = r
  · rw [ite_eq_left hx,ite_eq_left hx]
    refine h.2 i e he ?_
    rintro (ht|ht)
    · exact ha _ ht ((links he).trans hx)
    exact ha _ ht hx
  rw [ite_eq_right hx,ite_eq_right hx]

theorem together {r : Component u} (ha : ∀ l ∈ T, Region.parent u l ≠ r)
    (hx : atMark u x = r) (hy : atMark u y = r) : same u T x y := by
  intro f hf
  have he := (nodes u).mp (hx.trans hy.symm) _ (preserve hf ha)
  change node u x.1 x.2 = r at hx
  change node u y.1 y.2 = r at hy
  rw [restrictTo,restrictTo,ite_eq_left hx,ite_eq_left hy] at he
  exact he

end XY.Square.Cord
