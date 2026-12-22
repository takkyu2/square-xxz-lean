module

public import XXZ.BayKeys

/-!
# One sign per coarse cell plus three bits per flagged cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {H : Finset p.Blocks} {A : p.Blocks → Prop} {t : Tower k p q} {V : Finset q.Blocks}
  {f' : p.Blocks → Bool}

theorem key_inj (s : Tower k p q) (V : Finset q.Blocks) (H : Finset p.Blocks) :
    Set.InjOn (key s V H) (↑(fields p (Shore.inside s V) H)) := by
  intro f hf g hg he
  have hx := (mem_filter.mp hf).2
  have hy := (mem_filter.mp hg).2
  funext i
  by_cases hi : Shore.inside s V i
  · let P (i : p.Blocks) := decide (f i = g i)
    have hh (j : p.Blocks) (hj : s.up j = s.up i) (d : Dir) (hd : s.up (j+arrow p d) = s.up i) :
        P j = P (j+arrow p d) := by
      by_cases hm : j ∈ H
      · have hv := congrFun (congrFun (Prod.mk.inj he).2 ⟨j,hm⟩) d
        exact (show ∀ a b c d : Bool, decide (a=b) = decide (c=d) →
          decide (a=c) = decide (b=d) by decide) _ _ _ _ hv
      have hb : Shore.inside s V j := by rw [Shore.inside,hj]; exact hi
      have hc : Shore.inside s V (j+arrow p d) := by rw [Shore.inside,hd]; exact hi
      simp only [P,hx.2 j hb hm d hc,hy.2 j hb hm d hc]
    have hu : f (origin s (s.up i)) = g (origin s (s.up i)) :=
      congrFun (Prod.mk.inj he).1 ⟨s.up i,hi⟩
    exact of_decide_eq_true ((within s P (s.up i) hh i _ rfl (root s _)).trans
      (decide_eq_true hu))
  rw [hx.1 i hi,hy.1 i hi]

end XY.Square.Bay
