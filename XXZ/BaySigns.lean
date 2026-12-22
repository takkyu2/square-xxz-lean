module

public import XXZ.ShoreMarks

/-!
# Partial sign fields with possible changes only at flagged cells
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

def Simple (p : Layout L N) (A : p.Blocks → Prop) (H : Finset p.Blocks)
    (f : p.Blocks → Bool) :=
  (∀ i, ¬A i → f i = false) ∧
    ∀ i, A i → i ∉ H → ∀ d, A (i+arrow p d) → f i = f (i+arrow p d)

def fields (p : Layout L N) (A : p.Blocks → Prop) (H : Finset p.Blocks) :=
  univ.filter (Simple p A H)

def clip (A : X → Prop) (f : X → Bool) (i : X) := if A i then f i else false

theorem clipped {h : p.Blocks → Prop} (hf : ∀ i, ¬h i → ∀ d, f i = f (i+arrow p d)) :
    clip A f ∈ fields p A (Shore.faults p A h) := by
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ite_eq_right hi,?_⟩
  intro i hi hn d hd
  have hh : ¬h i := fun he => hn (mem_filter.mpr ⟨mem_univ _,hi,he⟩)
  simp [clip,hi,hd,hf i hh d]

theorem variation (hf : f ∈ fields p A H) : Reef.area p A f ≤ 3*H.card := by
  have hd (d : Dir) : ∑ i, Reef.gradient p A f d i ≤ H.card := by
    have he : H.card = ∑ i, if i ∈ H then 1 else (0 : ℕ) := by simp
    rw [he]
    refine sum_le_sum fun i _ => ?_
    simp only [Reef.gradient,Reef.edge,Reef.diff]
    split
    · rename_i hc
      rw [ite_eq_left (show i ∈ H from byContradiction fun he =>
        hc.2.2 ((mem_filter.mp hf).2.2 i hc.1 he d hc.2.1))]
    exact Nat.zero_le _
  exact (sum_le_sum (s:=univ) fun d _ => hd d).trans_eq (by simp [Ice.Dir])

end XY.Square.Bay
