module

public import XXZ.CordTransfer

/-!
# Recovering a large component from its unchanged volume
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

theorem share_or {P Q H : X → Prop} (ho : ∀ x, P x → ¬H x → Q x) :
    Facet.share P ≤ Facet.share Q + Facet.share H := by
  rw [Facet.share,Facet.share,Facet.share,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  by_cases hp : P i
  · by_cases hh : H i
    · simp [hp,hh];split <;> norm_num
    simp [hp,hh,ho i hp hh]
  simp [hp];split_ifs <;> norm_num

def large (M : Board L N) (I : Finset M.p.Blocks) (v : Story L N)
    (T' : Finset (Brook.Loop v)) (a : Mark L N) :=
  ∃ j ∈ I, 2*M.e < Facet.share (fun i => same v T' a (M.p.pos j i))

theorem bigger (h : Trace M u v R) (ht : marked u v R T T')
    (hm : 100*M.e < M.m) (hh : Sail.Room M u T I)
    {j : M.p.Blocks} (hj : j ∈ I) (hx : R x a) (he : atMark u x = M.owner u j) :
    large M I v T' a := by
  have hl : Facet.fraction (M.p.assignment u j) (M.owner u j) ≤
      Facet.share (fun i => same v T' a (M.p.pos j i)) + M.e := by
    refine le_trans ?_ (add_le_add le_rfl (h.small j))
    refine share_or (fun i hi hg => h.pull ht hx (not_not.mp hg)
      (together (fun l hl => hh.apart l hl _ hj) he hi))
  have hc : |Facet.fraction (M.p.assignment u j) (M.owner u j) - M.m| ≤ M.e :=
    (Ice.share_control M.scene.fine u j (hh.clean _ hj)).1
  exact ⟨j,hj,by linarith [(abs_le.mp hc).1,(abs_nonneg _).trans hc]⟩

end XY.Square.Cord
